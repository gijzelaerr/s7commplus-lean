import LeanS7CommPlus.Alarms
import LeanS7CommPlus.ProgramComments

/-!
# Values in alarm texts

An alarm text can hold tokens such as `@1%5.2f@`, which stand for the alarm's associated
value 1 shown in the format `%5.2f`. s7commplus fills them (`alarm._interpolate_associated_values`)
with Python's `%` operator; this module states what that gives.

- **Tokens** (`token`): `@`, one to nine ASCII digits, a format starting with `%` that holds no
  `@`, and `@`. They are replaced from left to right (`fill`). A token stays in the text when
  there is no such value, when the value's datatype is not one `decodeAssociated` reads, or when
  the format cannot show the value.
- **Values** (`decodeAssociated`): by the software datatype in the BLOB's root id.
- **Formats** (`formatValue`): text with exactly one conversion, `%`, flags out of `-+ #0`, a
  width, a precision, a length letter that means nothing, and one of `diuoxXeEfFgGcrsa`.
  `%%` stands for a percent sign. A format with a width or precision of four digits or more is
  refused (`hugeConversion`).

REAL and LREAL values are formatted from their exact value `mantissa * 2 ^ exponent` with
integers only, so nothing here depends on floating-point arithmetic: `roundDiv_close` proves
that the digits shown are the nearest ones, `roundDiv_exact` that a value with few enough
digits is shown exactly, and `shortest_readsBack` that the digits `%s` shows are read back as the same
LREAL. `fill_token` states what a token becomes, `fill_plain` that a text without `@` stays as
it is, and `layout_length` that a value fills at least its width.

Two things are not Python's behaviour in full: `%r` shows every character above U+00FF as
itself, where Python escapes those that are not printable, and `%c` of a surrogate code point
leaves the token, where Python makes a string that is not valid Unicode text.
-/

namespace LeanS7CommPlus
namespace AlarmText

/-! ## Associated values -/

/-- The exact value of a REAL or LREAL: `mantissa * 2 ^ exponent`, an infinity or no number. -/
inductive Real where
  | finite (negative : Bool) (mantissa : Nat) (exponent : Int)
  | infinite (negative : Bool)
  | nan
  deriving BEq, DecidableEq, Repr

/-- An IEEE 754 value from its bits, with `fraction` fraction bits and an exponent whose
    largest value is `top`. -/
def realOfBits (fraction top : Nat) (bits : Nat) : Real :=
  let m := bits % 2 ^ fraction
  let e := bits / 2 ^ fraction % (top + 1)
  let negative := bits / 2 ^ fraction / (top + 1) % 2 == 1
  -- the smallest exponent: 2 ^ (2 - (top + 1) / 2 - fraction)
  let least : Int := 2 - ((top + 1) / 2 : Nat) - (fraction : Nat)
  if e = top then (if m = 0 then .infinite negative else .nan)
  else if e = 0 then .finite negative m least
  else .finite negative (2 ^ fraction + m) (least + (e - 1 : Nat))

inductive Shown where
  | bool (value : Bool)
  | int (value : Int)
  | real (value : Real)
  | text (value : List Char)
  deriving BEq, DecidableEq, Repr

def natOf (bytes : List UInt8) : Nat := bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Two's complement of `n` in `bits` bits. -/
def signedOf (bits n : Nat) : Int := if n < 2 ^ (bits - 1) then n else (n : Int) - 2 ^ bits

def latin1 (bytes : List UInt8) : List Char := bytes.map fun b => Char.ofNat b.toNat

/-- An associated value from the software datatype in its BLOB's root id (s7commplus
    `_decode_associated_value`): 0x02000000 and the datatype, or 0x020Annnn and 0x020Bnnnn for a
    STRING and a WSTRING of nnnn characters. `none` when the datatype is another or the bytes
    are too few or too many. -/
def decodeAssociated (root : UInt32) (value : List UInt8) : Option Shown :=
  let r := root.toNat
  let sized (n : Nat) (f : Nat → Shown) : Option Shown := if value.length = n then some (f (natOf value)) else none
  if r = 0x02000013 ∨ r / 0x10000 = 0x020A then
    match value with
    | _ :: size :: rest => some (.text (latin1 (rest.take size.toNat)))
    | _ => none
  else if r = 0x0200003E ∨ r / 0x10000 = 0x020B then
    match value with
    | _ :: _ :: h :: l :: rest => some (.text (Comments.utf16be (rest.take (2 * (h.toNat * 256 + l.toNat)))))
    | _ => none
  else if r = 0x02000001 then value.head?.map fun b => .bool (b != 0)
  else if r = 0x02000002 ∨ r = 0x02000034 then value.head?.map fun b => .int b.toNat
  else if r = 0x02000003 then some (.text (latin1 (value.take 1)))
  else if r = 0x02000037 then sized 1 fun n => .int (signedOf 8 n)
  else if r = 0x02000004 ∨ r = 0x02000035 then sized 2 fun n => .int n
  else if r = 0x02000005 then sized 2 fun n => .int (signedOf 16 n)
  else if r = 0x02000006 ∨ r = 0x02000036 then sized 4 fun n => .int n
  else if r = 0x02000007 then sized 4 fun n => .int (signedOf 32 n)
  else if r = 0x02000008 then sized 4 fun n => .real (realOfBits 23 255 n)
  else if r = 0x02000030 then sized 8 fun n => .real (realOfBits 52 2047 n)
  else if r = 0x0200003D then some (.text (Comments.utf16be (value.take 2)))
  else none

/-! ## Digits -/

/-- `n / d` rounded to the nearest integer, a tie to the even one. -/
def roundDiv (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r < d then q else if d < 2 * r then q + 1 else q + q % 2

/-- `2 ^ e` and `10 ^ e` as fractions: the part above and the part below the line. -/
def above (b : Nat) (e : Int) : Nat := b ^ e.toNat
def below (b : Nat) (e : Int) : Nat := b ^ (-e).toNat

/-- `mantissa * 2 ^ exponent * 10 ^ scale` rounded to an integer. -/
def scaled (mantissa : Nat) (exponent scale : Int) : Nat :=
  roundDiv (mantissa * above 2 exponent * above 10 scale) (below 2 exponent * below 10 scale)

def decimal (n : Nat) : List Char := Nat.toDigits 10 n

/-- `digits` with zeros before them up to `count`. -/
def padZeros (count : Nat) (digits : List Char) : List Char :=
  List.replicate (count - digits.length) '0' ++ digits

/-- The decimal exponent of `mantissa * 2 ^ exponent`, which is not 0: the `k` with
    `10 ^ k ≤ value < 10 ^ (k + 1)`. -/
def magnitude (mantissa : Nat) (exponent : Int) : Int :=
  let n := mantissa * above 2 exponent
  let d := below 2 exponent
  if d ≤ n then ((decimal (n / d)).length - 1 : Nat)
  else
    -- the number of digits of d / n is the exponent of n / d, or one more than it
    let j := (decimal (d / n)).length - 1
    if d ≤ n * 10 ^ j then -(j : Int) else -(j + 1 : Nat)

/-- `count` significant digits of the value, as an integer and the exponent of its first digit. -/
def significant (mantissa : Nat) (exponent : Int) (count : Nat) : Nat × Int :=
  if mantissa = 0 then (0, 0)
  else
    let k := magnitude mantissa exponent
    let n := scaled mantissa exponent (count - 1 - k)
    if n = 10 ^ count then (10 ^ (count - 1), k + 1) else (n, k)

/-- Whether `digits * 10 ^ scale` is read back as the LREAL `mantissa * 2 ^ exponent`: it lies
    between the middles to the LREALs next to it, or on one of them when the mantissa is even.
    The LREAL below is half as far when the mantissa is `2 ^ 52`. -/
def readsBack (mantissa : Nat) (exponent : Int) (digits : Nat) (scale : Int) : Bool :=
  -- in units of 2 ^ (exponent - 2)
  let x := digits * above 10 scale * below 2 (exponent - 2)
  let unit := above 2 (exponent - 2) * below 10 scale
  let low := (4 * mantissa - if mantissa = 2 ^ 52 ∧ exponent ≠ -1074 then 1 else 2) * unit
  let high := (4 * mantissa + 2) * unit
  if mantissa % 2 = 0 then low ≤ x && x ≤ high else low < x && x < high

/-- The same value with a mantissa of 53 bits, or the smallest exponent an LREAL has. -/
def normal : Nat → Nat → Int → Nat × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e => if m < 2 ^ 52 ∧ -1074 < e then normal fuel (2 * m) (e - 1) else (m, e)

/-- The first of the candidates that is read back. -/
def shortestOf (m : Nat) (e k : Int) : List Nat → Option (Nat × Int)
  | [] => none
  | count :: rest =>
    let scale : Int := count - 1 - k
    let n := scaled m e scale
    match [n, n + 1, n - 1].find? fun c => readsBack m e c (-scale) with
    | some digits => some (digits, -scale)
    | none => shortestOf m e k rest

/-- The fewest digits that are read back as the value, as an integer and the exponent of its
    last digit. -/
def shortest (mantissa : Nat) (exponent : Int) : Option (Nat × Int) :=
  let (m, e) := normal 1200 mantissa exponent
  shortestOf m e (magnitude m e) ((List.range 17).map (· + 1))

/-- Digits with a point after the digit of exponent 0, `first` being the exponent of the first
    digit: the digits before and after the point. -/
def place (digits : List Char) (first : Int) : List Char × List Char :=
  if first < 0 then (['0'], List.replicate (-first - 1).toNat '0' ++ digits)
  else
    let count := first.toNat + 1
    (digits.take count ++ List.replicate (count - digits.length) '0', digits.drop count)

def joinPoint (whole fraction : List Char) (point : Bool) : List Char :=
  if fraction.isEmpty && !point then whole else whole ++ '.' :: fraction

/-- `e`, the sign and at least two digits of the exponent. -/
def exponentText (k : Int) : List Char :=
  'e' :: (if k < 0 then '-' else '+') :: padZeros 2 (decimal k.natAbs)

def dropZeros (digits : List Char) : List Char := (digits.reverse.dropWhile (· == '0')).reverse

/-- `%.pf` of a value that is not negative. -/
def fixedText (mantissa : Nat) (exponent : Int) (precision : Nat) (alternate : Bool) : List Char :=
  let digits := padZeros (precision + 1) (decimal (scaled mantissa exponent precision))
  let count := digits.length - precision
  joinPoint (digits.take count) (digits.drop count) alternate

/-- `%.pe`. -/
def scientificText (mantissa : Nat) (exponent : Int) (precision : Nat) (alternate : Bool) : List Char :=
  let (n, k) := significant mantissa exponent (precision + 1)
  let digits := padZeros (precision + 1) (decimal n)
  joinPoint (digits.take 1) (digits.drop 1) alternate ++ exponentText k

/-- `%.pg`: `p` significant digits, with an exponent when it is below -4 or at least `p`, and
    without zeros at the end unless `alternate`. -/
def generalText (mantissa : Nat) (exponent : Int) (precision : Nat) (alternate : Bool) : List Char :=
  let count := max precision 1
  let (n, k) := significant mantissa exponent count
  let digits := padZeros count (decimal n)
  let trim (fraction : List Char) := if alternate then fraction else dropZeros fraction
  if k < -4 ∨ (count : Int) ≤ k then
    joinPoint (digits.take 1) (trim (digits.drop 1)) alternate ++ exponentText k
  else
    let (whole, fraction) := place digits k
    joinPoint whole (trim fraction) alternate

/-- Python's `repr` of a value that is not negative: the fewest digits that are read back. -/
def reprText (mantissa : Nat) (exponent : Int) : List Char :=
  if mantissa = 0 then ['0', '.', '0']
  else
    let (n, scale) := (shortest mantissa exponent).getD
      (let (n, k) := significant mantissa exponent 17; (n, k - 16))
    let digits := decimal n
    let k := scale + (digits.length - 1 : Nat)
    let digits := dropZeros digits
    if -4 ≤ k ∧ k < 16 then
      let (whole, fraction) := place digits k
      whole ++ '.' :: (if fraction.isEmpty then ['0'] else fraction)
    else joinPoint (digits.take 1) (digits.drop 1) false ++ exponentText k

/-- A REAL or LREAL as Python's `str`. -/
def realText : Real → List Char
  | .finite negative m e => (if negative then ['-'] else []) ++ reprText m e
  | .infinite negative => (if negative then ['-'] else []) ++ ['i', 'n', 'f']
  | .nan => ['n', 'a', 'n']

/-! ## Formats -/

structure Spec where
  left : Bool := false
  plus : Bool := false
  blank : Bool := false
  alternate : Bool := false
  zero : Bool := false
  width : Nat := 0
  precision : Option Nat := none
  conversion : Char
  deriving BEq, DecidableEq, Repr

/-- The flags at the start, in any order. -/
def flags (spec : Spec) : List Char → Spec × List Char
  | '-' :: rest => flags { spec with left := true } rest
  | '+' :: rest => flags { spec with plus := true } rest
  | ' ' :: rest => flags { spec with blank := true } rest
  | '#' :: rest => flags { spec with alternate := true } rest
  | '0' :: rest => flags { spec with zero := true } rest
  | rest => (spec, rest)

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def number (digits : List Char) : Nat := digits.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- The conversion after its `%`, and what follows it. A width or precision given as `*` would
    take a second value, so it is read as an unknown conversion. -/
def parseSpec (text : List Char) : Option (Spec × List Char) :=
  let (spec, text) := flags { conversion := ' ' } text
  let spec := { spec with width := number (text.takeWhile isDigit) }
  let (spec, text) := match text.dropWhile isDigit with
    | '.' :: rest => ({ spec with precision := some (number (rest.takeWhile isDigit)) }, rest.dropWhile isDigit)
    | rest => (spec, rest)
  let text := match text with
    | 'h' :: rest | 'l' :: rest | 'L' :: rest => rest
    | _ => text
  match text with
  | conversion :: rest => some ({ spec with conversion }, rest)
  | [] => none

/-- A sign, a prefix such as `0x` and digits, filled up to the width. -/
def layout (spec : Spec) (sign pre digits : List Char) : List Char :=
  let fill := spec.width - (sign.length + pre.length + digits.length)
  if spec.left then sign ++ pre ++ digits ++ List.replicate fill ' '
  else if spec.zero then sign ++ pre ++ List.replicate fill '0' ++ digits
  else List.replicate fill ' ' ++ sign ++ pre ++ digits

def signText (spec : Spec) (negative : Bool) : List Char :=
  if negative then ['-'] else if spec.plus then ['+'] else if spec.blank then [' '] else []

def upper (text : List Char) : List Char := text.map Char.toUpper

/-- `%d`, `%o` and `%x` of an integer, the precision being the least number of digits. -/
def intText (spec : Spec) (value : Int) : List Char :=
  let base := if spec.conversion = 'o' then 8 else if spec.conversion = 'x' ∨ spec.conversion = 'X' then 16 else 10
  let digits := padZeros (spec.precision.getD 0) (Nat.toDigits base value.natAbs)
  let pre := if spec.alternate ∧ base ≠ 10 then ['0', if base = 8 then 'o' else 'x'] else []
  let sign := signText spec (value < 0)
  if spec.conversion = 'X' then layout spec sign (upper pre) (upper digits) else layout spec sign pre digits

/-- `%e`, `%f` and `%g` of a REAL or LREAL. -/
def realFormat (spec : Spec) (value : Real) : List Char :=
  let precision := spec.precision.getD 6
  let capital := spec.conversion.isUpper
  let (negative, digits) : Bool × List Char := match value with
    | .infinite negative => (negative, ['i', 'n', 'f'])
    | .nan => (false, ['n', 'a', 'n'])
    | .finite negative m e => (negative,
      if spec.conversion.toLower = 'f' then fixedText m e precision spec.alternate
      else if spec.conversion.toLower = 'e' then scientificText m e precision spec.alternate
      else generalText m e precision spec.alternate)
  layout spec (signText spec negative) [] (if capital then upper digits else digits)

/-- A text, cut to the precision and filled up to the width with spaces. -/
def textFormat (spec : Spec) (text : List Char) : List Char :=
  layout { spec with zero := false } [] [] (match spec.precision with | some p => text.take p | none => text)

/-- An integer from a REAL or LREAL, towards 0. -/
def truncated (negative : Bool) (mantissa : Nat) (exponent : Int) : Int :=
  let n : Int := (mantissa * above 2 exponent / below 2 exponent : Nat)
  if negative then -n else n

def hexDigits (count n : Nat) : List Char := padZeros count (Nat.toDigits 16 n)

/-- One character in Python's `repr` (or `ascii`) of a text quoted with `quote`. -/
def escaped (onlyAscii : Bool) (quote c : Char) : List Char :=
  let n := c.toNat
  if c = quote ∨ c = '\\' then ['\\', c]
  else if c = '\t' then ['\\', 't'] else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
  else if 32 ≤ n ∧ n < 127 then [c]
  else if ¬onlyAscii ∧ (0xFF < n ∨ (0xA0 < n ∧ n ≠ 0xAD)) then [c]
  else if n < 256 then '\\' :: 'x' :: hexDigits 2 n
  else if n < 65536 then '\\' :: 'u' :: hexDigits 4 n
  else '\\' :: 'U' :: hexDigits 8 n

def quoted (onlyAscii : Bool) (text : List Char) : List Char :=
  let quote := if text.contains '\'' && !text.contains '"' then '"' else '\''
  quote :: text.flatMap (escaped onlyAscii quote) ++ [quote]

/-- A value as Python's `str`. -/
def Shown.str : Shown → List Char
  | .bool value => if value then ['T', 'r', 'u', 'e'] else ['F', 'a', 'l', 's', 'e']
  | .int value => (if value < 0 then ['-'] else []) ++ decimal value.natAbs
  | .real value => realText value
  | .text value => value

/-- A value as an integer: a BOOL is 0 or 1. -/
def Shown.int? : Shown → Option Int
  | .bool value => some (if value then 1 else 0)
  | .int value => some value
  | _ => none

/-- A value as `%d` takes it: a REAL or LREAL is cut towards 0. -/
def Shown.whole? : Shown → Option Int
  | .bool value => some (if value then 1 else 0)
  | .int value => some value
  | .real (.finite negative m e) => some (truncated negative m e)
  | _ => none

/-- A value as `%f` takes it. -/
def Shown.real? : Shown → Option Real
  | .bool value => some (.finite false (if value then 1 else 0) 0)
  | .int value => some (.finite (value < 0) value.natAbs 0)
  | .real value => some value
  | .text _ => none

/-- A value as `%c` takes it: a text of one character, or an integer that is a character's
    code point. -/
def Shown.char? : Shown → Option Char
  | .text [c] => some c
  | value => value.int?.bind fun n => if 0 ≤ n ∧ n.toNat.isValidChar then some (Char.ofNat n.toNat) else none

/-- A value as `%r` shows it, or `%a` with `onlyAscii`. -/
def Shown.repr (onlyAscii : Bool) : Shown → List Char
  | .text t => quoted onlyAscii t
  | value => value.str

/-- The value shown by a conversion other than `%%`; `none` when it cannot show it. -/
def convert (spec : Spec) (value : Shown) : Option (List Char) :=
  if spec.conversion = 's' then some (textFormat spec value.str)
  else if spec.conversion ∈ ['r', 'a'] then some (textFormat spec (value.repr (spec.conversion = 'a')))
  else if spec.conversion ∈ ['d', 'i', 'u'] then value.whole?.map (intText spec)
  else if spec.conversion ∈ ['o', 'x', 'X'] then value.int?.map (intText spec)
  else if spec.conversion.toLower ∈ ['e', 'f', 'g'] then value.real?.map (realFormat spec)
  else if spec.conversion = 'c' then value.char?.map fun c => textFormat { spec with precision := none } [c]
  else none

/-- Python's `format % value`: text with conversions that take exactly one value in all. `used`
    says whether the value has been taken; `fuel` is at least the length of the text. -/
def formatWith (value : Shown) : Nat → Bool → List Char → Option (List Char)
  | _, used, [] => if used then some [] else none
  | 0, _, _ :: _ => none
  | fuel + 1, used, '%' :: '%' :: text => (formatWith value fuel used text).map ('%' :: ·)
  | fuel + 1, used, '%' :: text => do
    if used then none
    let (spec, rest) ← parseSpec text
    pure ((← convert spec value) ++ (← formatWith value fuel true rest))
  | fuel + 1, used, c :: text => (formatWith value fuel used text).map (c :: ·)

def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Four digits in a row at the start of the text. -/
def fourDigits (text : List Char) : Bool := (text.take 4).length = 4 && (text.take 4).all isDigit

/-- Whether four digits in a row come before the next `%` or letter. -/
def longNumber : List Char → Bool
  | [] => false
  | c :: rest => fourDigits (c :: rest) || (c != '%' && !isLetter c && longNumber rest)

/-- A conversion with a width or precision of four digits or more (s7commplus `_HUGE_CONVERSION`). -/
def hugeConversion : List Char → Bool
  | [] => false
  | '%' :: rest => longNumber rest || hugeConversion rest
  | _ :: rest => hugeConversion rest

def formatValue (format : List Char) (value : Shown) : Option (List Char) :=
  if hugeConversion format then none else formatWith value format.length false format

/-! ## Tokens -/

/-- The element types a token can name between its number and its format, as in `@5W%d@`. -/
def isElement (c : Char) : Bool := ['B', 'C', 'D', 'I', 'O', 'R', 'T', 'W', 'X', 'Y'].contains c

/-- The bytes of an element type; `T` has no size. -/
def elementSize : Option Char → Option Nat
  | some c =>
    if c = 'B' ∨ c = 'C' ∨ c = 'Y' then some 1
    else if c = 'W' ∨ c = 'I' then some 2
    else if c = 'D' ∨ c = 'X' ∨ c = 'R' then some 4
    else if c = 'O' then some 8
    else none
  | none => none

/-- The element type at the start of a token's rest, and what follows it. -/
def splitElement : List Char → Option Char × List Char
  | c :: rest => if isElement c then (some c, rest) else (none, c :: rest)
  | [] => (none, [])

structure Token where
  digits : List Char
  element : Option Char
  /-- The format, with its `%`. -/
  format : List Char
  deriving BEq, DecidableEq, Repr

/-- The token as the text writes it, without the `@` before it. -/
def Token.text (t : Token) : List Char := t.digits ++ t.element.toList ++ t.format ++ ['@']

/-- A token after its `@`, and what follows the closing `@`. -/
def token (text : List Char) : Option (Token × List Char) :=
  let digits := text.takeWhile isDigit
  match (splitElement (text.dropWhile isDigit)).2 with
  | '%' :: rest =>
    let format := rest.takeWhile (· != '@')
    match rest.dropWhile (· != '@') with
    | '@' :: after =>
      if digits = [] ∨ 9 < digits.length ∨ format = [] then none
      else some ({ digits, element := (splitElement (text.dropWhile isDigit)).1, format := '%' :: format }, after)
    | _ => none
  | _ => none

theorem splitElement_text (text : List Char) :
    (splitElement text).1.toList ++ (splitElement text).2 = text := by
  cases text with
  | nil => rfl
  | cons c rest => simp only [splitElement]; split <;> rfl

theorem token_text {text after : List Char} {t : Token} (h : token text = some (t, after)) :
    text = t.text ++ after := by
  unfold token at h
  simp only at h
  split at h
  · rename_i rest hrest
    split at h
    · rename_i after' hafter
      split at h
      · cases h
      · cases h
        have h₁ := List.takeWhile_append_dropWhile (p := isDigit) (l := text)
        have h₂ := List.takeWhile_append_dropWhile (p := fun c => c != '@') (l := rest)
        have h₃ := splitElement_text (text.dropWhile isDigit)
        rw [hrest] at h₃
        rw [hafter] at h₂
        simp only [Token.text, List.append_assoc, List.cons_append, List.nil_append]
        rw [h₂, h₃, h₁]
    · cases h
  · cases h

/-! ## The values the tokens name -/

/-- The value of a token: the bytes of an integer or of an element of the packed values, or
    the value itself. -/
inductive Arg where
  | bytes (value : List UInt8)
  | shown (value : Shown)
  deriving BEq, DecidableEq, Repr

/-- The low `count` bytes of a number, the highest first. -/
def bytesOf : Nat → Nat → List UInt8
  | 0, _ => []
  | count + 1, n => bytesOf count (n / 256) ++ [UInt8.ofNat n]

/-- The bytes of a system diagnostics alarm: when no value has a type, the second holds them all. -/
def packed (values : List (UInt32 × List UInt8)) : Option (List UInt8) :=
  match values with
  | _ :: (_, bytes) :: _ => if values.all (·.1 == 0) then some bytes else none
  | _ => none

/-- Value `index` as an element type (s7commplus `_AssociatedValues.get`): element `index` of
    the packed values, counted from 1, or associated value `index`, counted from 0. -/
def argument (values : List (UInt32 × List UInt8)) (index : Nat) (element : Option Char) : Option Arg :=
  match packed values with
  | some all => do
    let size ← elementSize element
    let bytes := (all.drop ((index - 1) * size)).take size
    if index ≠ 0 ∧ bytes.length = size then some (.bytes bytes) else none
  | none => do
    let (root, raw) ← values[index]?
    let value ← decodeAssociated root raw
    match elementSize element, value.int? with
    | some size, some n => some (.bytes (bytesOf size (n % ((2 ^ (8 * size) : Nat) : Int)).toNat))
    | _, _ => some (.shown value)

/-- The size in bytes of associated value `index`, 0 without it. -/
def rootSize (values : List (UInt32 × List UInt8)) (index : Nat) : Nat := (values[index]?.map (·.2.length)).getD 0

/-- An integer as the unsigned number of its bytes (`_unsigned`). -/
def Arg.unsigned (size : Nat) : Arg → Option Nat
  | .bytes value => some (natOf value)
  | .shown value => value.int?.map fun (n : Int) => if 0 ≤ n then n.toNat else (n + ((2 ^ (8 * size) : Nat) : Int)).toNat

/-- The letter of the conversion at the start of a text, without its `%`: the letter after `h`,
    `l` or `L` when there is one. -/
def conversionAt (text : List Char) : Option Char :=
  let text := ((text.dropWhile (['-', '+', ' ', '#', '0'].contains ·)).dropWhile isDigit)
  let text := match text with
    | '.' :: rest => rest.dropWhile isDigit
    | _ => text
  match text with
  | c :: d :: _ => if ['h', 'l', 'L'].contains c && isLetter d then some d else if isLetter c then some c else none
  | [c] => if isLetter c then some c else none
  | [] => none

/-- The letter of the first conversion in a format (`_CONVERSION`). -/
def conversionOf : List Char → Option Char
  | [] => none
  | '%' :: rest => match conversionAt rest with
    | some c => some c
    | none => conversionOf rest
  | _ :: rest => conversionOf rest

/-- The width and letter of a format that is one hexadecimal or binary conversion
    (`_HEX_OR_BINARY`), which fills with zeros. -/
def paddedRadix : List Char → Option (Nat × Char)
  | '%' :: rest =>
    match rest.dropWhile isDigit with
    | [c] => if (rest.takeWhile isDigit).length ≤ 3 ∧ (c = 'x' ∨ c = 'X' ∨ c = 'b') then
        some (number (rest.takeWhile isDigit), c) else none
    | _ => none
  | _ => none

/-- `n` in the base of `%x`, `%X` or `%b`, with zeros before it up to the width. -/
def radixText (width : Nat) (conversion : Char) (n : Nat) : List Char :=
  let digits := padZeros width (Nat.toDigits (if conversion = 'b' then 2 else 16) n)
  if conversion = 'X' then upper digits else digits

/-- Bytes as the text they are in Latin-1: a character that cannot be printed is a space, and
    the spaces around it are dropped. -/
def printedText (bytes : List UInt8) : List Char :=
  let chars := (latin1 bytes).map fun c =>
    let n := c.toNat
    if (32 ≤ n ∧ n < 127) ∨ (160 < n ∧ n ≠ 173) then c else ' '
  ((chars.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- A value as the conversion of a token shows it (s7commplus `_show`), `none` when it cannot. -/
def showArg (format : List Char) (element : Option Char) (size : Nat) (value : Arg) : Option (List Char) := do
  if hugeConversion format then none
  let kind ← conversionOf format
  let isInteger := match value with
    | .shown (.real _) | .shown (.text _) => false
    | _ => true
  if ['x', 'X', 'b', 'u', 'o'].contains kind && isInteger then
    let n ← value.unsigned size
    match paddedRadix format with
    | some (width, conversion) => some (radixText width conversion n)
    | none => formatValue format (.int n)
  else match value with
    | .shown value => formatValue format value
    | .bytes bytes =>
      if ['e', 'E', 'f', 'F', 'g', 'G'].contains kind then
        if element = some 'O' then formatValue format (.real (realOfBits 52 2047 (natOf bytes)))
        else if element = some 'R' ∨ element = some 'X' ∨ element = some 'D' then
          formatValue format (.real (realOfBits 23 255 (natOf bytes)))
        else none
      else if kind = 's' then formatValue format (.text (printedText bytes))
      else if kind = 'd' ∨ kind = 'i' then formatValue format (.int (signedOf (8 * bytes.length) (natOf bytes)))
      else formatValue format (.int (natOf bytes))

/-! ## Text lists in tokens -/

/-- A text list as a token names it. -/
inductive ListName where
  | number (number : Nat)
  | name (name : List Char)
  deriving BEq, DecidableEq, Repr

/-- The text of a value in a text list, in the language the text is filled in for. -/
abbrev Lookup := ListName → Nat → Option (List Char)

/-- No text lists. -/
def noLists : Lookup := fun _ _ => none

/-- What follows `%t#` in a token that uses a text list (`_TEXT_LIST`). -/
def listName? : List Char → Option (List Char)
  | '%' :: rest => match rest.dropWhile isDigit with
    | 't' :: '#' :: c :: name => some (c :: name)
    | _ => none
  | _ => none

/-- The list `%t#NAME` uses: `280` and `280K` are list 280, `7W` the list whose number is in
    word 7, and any other text a list of that name. -/
def listOf (values : List (UInt32 × List UInt8)) (name : List Char) : Option ListName :=
  let digits := name.takeWhile isDigit
  let constant := some (ListName.number (number digits))
  if digits = [] ∨ 9 < digits.length then some (.name name)
  else match name.dropWhile isDigit with
    | [] => constant
    | [c] =>
      if c = 'K' then constant
      else if ['B', 'C', 'D', 'I', 'W', 'X', 'Y'].contains c then
        ((argument values (number digits) (some c)).bind (·.unsigned (rootSize values (number digits)))).map .number
      else some (.name name)
    | _ => some (.name name)

/-- How many texts of lists one alarm text may look up (`_MAX_TEXT_LIST_LOOKUPS`), and how deep
    the texts of lists may use other lists (`_MAX_TEXT_LIST_DEPTH`). -/
def maxLookups : Nat := 1000
def maxDepth : Nat := 8

/-- What a token that uses no text list becomes: the value in its format, or the token itself. -/
def replacement (values : List (UInt32 × List UInt8)) (t : Token) : List Char :=
  let index := number t.digits
  ((argument values index t.element).bind (showArg t.format t.element (rootSize values index))).getD ('@' :: t.text)

/-- A text with its tokens filled in, from left to right. `depth` more levels of text lists may
    be used, and `used` texts of lists were looked up before; the second result counts them. -/
def fillFrom (lists : Lookup) (values : List (UInt32 × List UInt8)) : Nat → Nat → List Char → List Char × Nat
  | _, used, [] => ([], used)
  | depth, used, c :: rest =>
    if c = '@' then
      match _htoken : token rest with
      | some (t, after) =>
        let (shown, used) := match listName? t.format, depth with
          | none, _ => (replacement values t, used)
          | some _, 0 => ('@' :: t.text, used)
          | some name, depth + 1 =>
            let index := number t.digits
            match (argument values index t.element).bind (·.unsigned (rootSize values index)) with
            | none => ('@' :: t.text, used)
            | some value =>
              if maxLookups ≤ used then ('@' :: t.text, used)
              else match (listOf values name).bind (lists · value) with
                | none => ('@' :: t.text, used + 1)
                | some text => fillFrom lists values depth (used + 1) text
        let (filled, used) := fillFrom lists values depth used after
        (shown ++ filled, used)
      | none =>
        let (filled, used) := fillFrom lists values depth used rest
        (c :: filled, used)
    else
      let (filled, used) := fillFrom lists values depth used rest
      (c :: filled, used)
termination_by depth _ text => (depth, text.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · apply Prod.Lex.right
    have := congrArg List.length (token_text _htoken)
    simp [Token.text] at this ⊢
    omega
  · apply Prod.Lex.right; simp
  · apply Prod.Lex.right; simp

/-- A text with its tokens filled in from an alarm's associated values and the text lists
    (s7commplus `_interpolate_associated_values`). -/
def fill (values : List (UInt32 × List UInt8)) (text : List Char) (lists : Lookup := noLists) : List Char :=
  (fillFrom lists values maxDepth 0 text).1

/-! ## The texts of an alarm -/

/-- The bytes that can follow the first byte `b` of a UTF-8 character: how many, and the range
    of the first of them. -/
def utf8Lead (b : Nat) : Option (Nat × Nat × Nat) :=
  if 0xC2 ≤ b ∧ b ≤ 0xDF then some (1, 0x80, 0xBF)
  else if b = 0xE0 then some (2, 0xA0, 0xBF)
  else if b = 0xED then some (2, 0x80, 0x9F)
  else if 0xE1 ≤ b ∧ b ≤ 0xEF then some (2, 0x80, 0xBF)
  else if b = 0xF0 then some (3, 0x90, 0xBF)
  else if 0xF1 ≤ b ∧ b ≤ 0xF3 then some (3, 0x80, 0xBF)
  else if b = 0xF4 then some (3, 0x80, 0x8F)
  else none

/-- Python's `decode("utf-8", errors="replace")`: the longest start of a character that is cut
    short or goes wrong becomes one U+FFFD. `pending` is the character read so far, how many
    bytes it still needs and the range of the next. -/
def utf8Replace : Option (Nat × Nat × Nat × Nat) → List UInt8 → List Char
  | none, [] => []
  | some _, [] => ['\uFFFD']
  | none, b :: rest =>
    if b < 0x80 then Char.ofNat b.toNat :: utf8Replace none rest
    else match utf8Lead b.toNat with
      | some (count, low, high) => utf8Replace (some (b.toNat % 2 ^ (6 - count), count, low, high)) rest
      | none => '\uFFFD' :: utf8Replace none rest
  | some (value, count, low, high), b :: rest =>
    if low ≤ b.toNat ∧ b.toNat ≤ high then
      let value := value * 64 + b.toNat % 64
      if count ≤ 1 then Char.ofNat value :: utf8Replace none rest
      else utf8Replace (some (value, count - 1, 0x80, 0xBF)) rest
    else
      -- the byte starts the next character
      '\uFFFD' :: (if b < 0x80 then Char.ofNat b.toNat :: utf8Replace none rest
        else match utf8Lead b.toNat with
          | some (count, low, high) => utf8Replace (some (b.toNat % 2 ^ (6 - count), count, low, high)) rest
          | none => '\uFFFD' :: utf8Replace none rest)

/-- Bytes as text: their UTF-8 text when they are valid UTF-8. -/
def utf8Text (raw : ByteArray) : List Char :=
  match String.fromUTF8? raw with
  | some text => text.toList
  | none => utf8Replace none raw.toList

/-- One text of an alarm with its tokens filled in. -/
def shownText (record : AlarmRecord) (raw : ByteArray) (lists : Lookup := noLists) : String :=
  String.ofList (fill (record.associated.map fun (root, data) => (root, data.toList)) (utf8Text raw) lists)

/-- The texts of an alarm in one language, as s7commplus's `AlarmText` holds them. -/
structure ShownTexts where
  languageId : Nat
  infoText : String
  alarmText : String
  additionalTexts : List String
  deriving BEq, DecidableEq, Repr

/-- The LCID of texts that hold for every language. -/
def invariantLanguage : Nat := 127

/-- The text lists of a program: the languages they are in and the lookup for each. -/
structure Lists where
  languages : List Nat
  lookup : Nat → Lookup

/-- The texts an alarm came with, and with text lists its texts for every language once more for
    each of their languages it does not have: only the lists translate those. -/
def languageTexts (record : AlarmRecord) (lists : Option Lists) : List AlarmTexts :=
  match lists, record.texts.find? (·.languageId == invariantLanguage) with
  | some lists, some template =>
    lists.languages.foldl (fun texts language =>
      if texts.any (·.languageId == language) then texts else texts ++ [{ template with languageId := language }])
      record.texts
  | _, _ => record.texts

/-- The texts of an alarm in the languages asked for, or in every language sent (s7commplus
    `_alarm_texts`). -/
def shownTexts (record : AlarmRecord) (languages : Option (List Nat) := none) (lists : Option Lists := none) :
    List ShownTexts :=
  ((languageTexts record lists).filter fun t => languages.all (·.contains t.languageId)).map fun t =>
    let filled (raw : ByteArray) := shownText record raw ((lists.map (·.lookup t.languageId)).getD noLists)
    { languageId := t.languageId, infoText := filled t.infoText, alarmText := filled t.alarmText,
      additionalTexts := t.additionalTexts.map filled }

/-! ## Theorems -/

theorem fillFrom_append_plain (lists : Lookup) (values : List (UInt32 × List UInt8)) (depth used : Nat)
    (before text : List Char) (h : '@' ∉ before) :
    fillFrom lists values depth used (before ++ text) =
      (before ++ (fillFrom lists values depth used text).1, (fillFrom lists values depth used text).2) := by
  induction before with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, fillFrom, ite_eq_right (Ne.symm h.1), ih h.2]
    rfl

/-- A text without `@` stays as it is. -/
theorem fill_plain (values : List (UInt32 × List UInt8)) (text : List Char) (lists : Lookup) (h : '@' ∉ text) :
    fill values text lists = text := by
  have := fillFrom_append_plain lists values maxDepth 0 text [] h
  rw [List.append_nil] at this
  simp [fill, this, fillFrom]

theorem token_of (t : Token) (format after : List Char) (hd : t.digits.all isDigit = true) (hne : t.digits ≠ [])
    (hlen : t.digits.length ≤ 9) (he : ∀ c ∈ t.element, isElement c = true) (hformat : t.format = '%' :: format)
    (hf : format ≠ []) (hat : '@' ∉ format) : token (t.text ++ after) = some (t, after) := by
  obtain ⟨digits, element, _⟩ := t
  subst hformat
  simp only at hd hne hlen he ⊢
  have hd' : ∀ c ∈ digits, isDigit c = true := List.all_eq_true.mp hd
  have hf' : ∀ c ∈ format, (c != '@') = true := by
    intro c hc
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact hat hc
  have hp : isDigit '%' = false := by decide
  have hpe : isElement '%' = false := by decide
  have hnd : ∀ c, isElement c = true → isDigit c = false := by
    intro c hc
    simp only [isElement, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  have hs : splitElement ((digits ++ element.toList ++ '%' :: format ++ ['@'] ++ after).dropWhile isDigit) =
      (element, '%' :: (format ++ '@' :: after)) := by
    cases element with
    | none =>
      simp [List.dropWhile_append_of_pos hd', hp, splitElement, hpe]
    | some c =>
      have hc := he c rfl
      simp [List.dropWhile_append_of_pos hd', hnd c hc, splitElement, hc]
  have ht : (digits ++ element.toList ++ '%' :: format ++ ['@'] ++ after).takeWhile isDigit = digits := by
    cases element with
    | none => simp [List.takeWhile_append_of_pos hd', hp]
    | some c => simp [List.takeWhile_append_of_pos hd', hnd c (he c rfl)]
  unfold token
  simp only [Token.text, hs, ht]
  simp only [List.takeWhile_append_of_pos hf', List.dropWhile_append_of_pos hf', List.takeWhile_cons,
    List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, List.append_nil]
  rw [ite_eq_right]
  simp only [hne, hf, or_false, false_or]
  omega

/-- A token that uses no text list is replaced by its value in its format, and the texts
    around it are filled on their own. -/
theorem fillFrom_token (lists : Lookup) (values : List (UInt32 × List UInt8)) (depth used : Nat)
    (before : List Char) (t : Token) (format after : List Char) (hb : '@' ∉ before)
    (hd : t.digits.all isDigit = true) (hne : t.digits ≠ []) (hlen : t.digits.length ≤ 9)
    (he : ∀ c ∈ t.element, isElement c = true) (hformat : t.format = '%' :: format) (hf : format ≠ [])
    (hat : '@' ∉ format) (hlist : listName? t.format = none) :
    (fillFrom lists values depth used (before ++ '@' :: (t.text ++ after))).1 =
      before ++ replacement values t ++ (fillFrom lists values depth used after).1 := by
  rw [fillFrom_append_plain _ _ _ _ _ _ hb, fillFrom, ite_eq_left rfl]
  have ht := token_of t format after hd hne hlen he hformat hf hat
  split
  · rename_i t' after' h
    rw [ht] at h
    cases h
    simp [hlist]
  · rename_i h
    rw [ht] at h
    cases h

/-- The same of a whole text. -/
theorem fill_token (lists : Lookup) (values : List (UInt32 × List UInt8)) (before : List Char) (t : Token)
    (format after : List Char) (hb : '@' ∉ before) (ha : '@' ∉ after)
    (hd : t.digits.all isDigit = true) (hne : t.digits ≠ []) (hlen : t.digits.length ≤ 9)
    (he : ∀ c ∈ t.element, isElement c = true) (hformat : t.format = '%' :: format) (hf : format ≠ [])
    (hat : '@' ∉ format) (hlist : listName? t.format = none) :
    fill values (before ++ '@' :: (t.text ++ after)) lists = before ++ replacement values t ++ after := by
  rw [fill, fillFrom_token lists values _ _ before t format after hb hd hne hlen he hformat hf hat hlist]
  rw [show (fillFrom lists values maxDepth 0 after).1 = after from fill_plain values after lists ha]

/-- A token that uses a text list is replaced by the text of its value there, in which tokens
    are filled in too, one level of lists deeper. -/
theorem fillFrom_list (lists : Lookup) (values : List (UInt32 × List UInt8)) (depth used : Nat)
    (before : List Char) (t : Token) (format after name text : List Char) (list : ListName) (arg : Arg) (value : Nat)
    (hb : '@' ∉ before) (hd : t.digits.all isDigit = true) (hne : t.digits ≠ []) (hlen : t.digits.length ≤ 9)
    (he : ∀ c ∈ t.element, isElement c = true) (hformat : t.format = '%' :: format) (hf : format ≠ [])
    (hat : '@' ∉ format) (hname : listName? t.format = some name) (hlist : listOf values name = some list)
    (harg : argument values (number t.digits) t.element = some arg)
    (hvalue : arg.unsigned (rootSize values (number t.digits)) = some value) (hused : used < maxLookups)
    (htext : lists list value = some text) :
    (fillFrom lists values (depth + 1) used (before ++ '@' :: (t.text ++ after))).1 =
      before ++ (fillFrom lists values depth (used + 1) text).1 ++
        (fillFrom lists values (depth + 1) (fillFrom lists values depth (used + 1) text).2 after).1 := by
  rw [fillFrom_append_plain _ _ _ _ _ _ hb, fillFrom, ite_eq_left rfl]
  have ht := token_of t format after hd hne hlen he hformat hf hat
  split
  · rename_i t' after' h
    rw [ht] at h
    cases h
    simp [hname, hlist, harg, hvalue, htext, Nat.not_le.mpr hused]
  · rename_i h
    rw [ht] at h
    cases h

/-- No text looks up more than `maxLookups` texts of lists, however the lists use each other. -/
theorem fillFrom_used (lists : Lookup) (values : List (UInt32 × List UInt8)) :
    (depth used : Nat) → (text : List Char) → used ≤ maxLookups →
      (fillFrom lists values depth used text).2 ≤ maxLookups
  | _, _, [], h => by simpa [fillFrom] using h
  | depth, used, c :: rest, h => by
    rw [fillFrom]
    split
    · split
      · rename_i t after htoken
        have hsize : after.length < (c :: rest).length := by
          have := congrArg List.length (token_text htoken)
          simp [Token.text] at this ⊢
          omega
        refine fillFrom_used lists values depth _ after ?_
        split
        · exact h
        · exact h
        · rename_i name depth _
          simp only
          split
          · exact h
          · split
            · exact h
            · rename_i hfree
              have hnext : used + 1 ≤ maxLookups := by omega
              split
              · exact hnext
              · exact fillFrom_used lists values depth _ _ hnext
      · exact fillFrom_used lists values depth _ rest h
    · exact fillFrom_used lists values depth _ rest h
termination_by depth _ text => (depth, text.length)

/-- A token stays when there is no such value. -/
theorem replacement_missing (values : List (UInt32 × List UInt8)) (t : Token) (hp : packed values = none)
    (h : values.length ≤ number t.digits) : replacement values t = '@' :: t.text := by
  simp [replacement, argument, hp, List.getElem?_eq_none h]

/-- Otherwise it is the value as its conversion shows it. -/
theorem replacement_shown {values : List (UInt32 × List UInt8)} {t : Token} {arg : Arg} {shown : List Char}
    (ha : argument values (number t.digits) t.element = some arg)
    (hs : showArg t.format t.element (rootSize values (number t.digits)) arg = some shown) :
    replacement values t = shown := by
  simp [replacement, ha, hs]

theorem bytesOf_length (count n : Nat) : (bytesOf count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp [bytesOf, ih]

/-- The bytes of a number are that number. -/
theorem natOf_bytesOf (count n : Nat) (h : n < 256 ^ count) : natOf (bytesOf count n) = n := by
  induction count generalizing n with
  | zero => simp only [Nat.pow_zero] at h; simp [bytesOf, natOf]; omega
  | succ count ih =>
    have hd : n / 256 < 256 ^ count := by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
    have := ih _ hd
    simp only [natOf] at this
    simp only [bytesOf, natOf, List.foldl_append, List.foldl_cons, List.foldl_nil, this, UInt8.toNat_ofNat']
    omega

/-- The rounded quotient is a nearest integer: at most half a divisor away. -/
theorem roundDiv_close (n d : Nat) (hd : 0 < d) :
    2 * n ≤ 2 * (roundDiv n d * d) + d ∧ 2 * (roundDiv n d * d) ≤ 2 * n + d := by
  have hdiv := Nat.div_add_mod n d
  have hmod := Nat.mod_lt n hd
  have hmul : d * (n / d) = n / d * d := Nat.mul_comm _ _
  unfold roundDiv
  simp only
  split
  · omega
  · split
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rcases Nat.mod_two_eq_zero_or_one (n / d) with h | h
      · rw [h, Nat.add_zero]; omega
      · rw [h, Nat.add_mul, Nat.one_mul]; omega

/-- A tie goes to the even neighbour. -/
theorem roundDiv_tie (n d : Nat) (h : 2 * (n % d) = d) : roundDiv n d % 2 = 0 := by
  unfold roundDiv
  simp only [h, Nat.lt_irrefl, ite_false]
  omega

theorem roundDiv_exact (q d : Nat) (hd : 0 < d) : roundDiv (q * d) d = q := by
  simp [roundDiv, Nat.mul_div_cancel _ hd, hd]

theorem below_pos (b : Nat) (e : Int) (hb : 0 < b) : 0 < below b e := Nat.pow_pos hb

/-- `%.pf` shows the integer nearest to `value * 10 ^ p`: with `value = above / below`, the
    digits `n` satisfy `|n * below - above * 10 ^ p| ≤ below / 2`. -/
theorem scaled_close (mantissa : Nat) (exponent scale : Int) :
    let n := mantissa * above 2 exponent * above 10 scale
    let d := below 2 exponent * below 10 scale
    2 * n ≤ 2 * (scaled mantissa exponent scale * d) + d ∧ 2 * (scaled mantissa exponent scale * d) ≤ 2 * n + d :=
  roundDiv_close _ _ (Nat.mul_pos (below_pos _ _ (by decide)) (below_pos _ _ (by decide)))

theorem shortestOf_readsBack {m : Nat} {e k : Int} {counts : List Nat} {digits : Nat} {scale : Int}
    (h : shortestOf m e k counts = some (digits, scale)) : readsBack m e digits scale = true := by
  induction counts with
  | nil => cases h
  | cons count rest ih =>
    simp only [shortestOf] at h
    split at h
    · rename_i found hfound
      cases h
      exact List.find?_some (p := fun c => readsBack m e c (-(count - 1 - k))) hfound
    · exact ih h

/-- The digits `%s` shows of a REAL or LREAL are read back as the same LREAL. -/
theorem shortest_readsBack {mantissa digits : Nat} {exponent scale : Int}
    (h : shortest mantissa exponent = some (digits, scale)) :
    readsBack (normal 1200 mantissa exponent).1 (normal 1200 mantissa exponent).2 digits scale = true :=
  shortestOf_readsBack h

/-- A shown value fills at least its width. -/
theorem layout_length (spec : Spec) (sign pre digits : List Char) :
    (layout spec sign pre digits).length = max spec.width (sign.length + pre.length + digits.length) := by
  unfold layout
  simp only
  split
  · simp; omega
  · split <;> (simp; omega)

/-- `%d` of an integer is its sign and its decimal digits. -/
theorem formatValue_d (n : Int) :
    formatValue ['%', 'd'] (.int n) = some ((if n < 0 then ['-'] else []) ++ decimal n.natAbs) := by
  have h : hugeConversion ['%', 'd'] = false := by decide
  have hp : parseSpec ['d'] = some ({ conversion := 'd' }, []) := by decide
  simp only [formatValue, h, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]
  by_cases hn : n < 0 <;>
    simp [formatWith, hp, convert, Shown.whole?, intText, layout, signText, padZeros, decimal, hn]

/-- `%s` of a text is the text. -/
theorem formatValue_s (text : List Char) : formatValue ['%', 's'] (.text text) = some text := by
  have h : hugeConversion ['%', 's'] = false := by decide
  have hp : parseSpec ['s'] = some ({ conversion := 's' }, []) := by decide
  simp only [formatValue, h, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil]
  simp [formatWith, hp, convert, Shown.str, textFormat, layout]

/-- A text that is valid UTF-8 and holds no `@` is shown as it was sent. -/
theorem shownText_plain (record : AlarmRecord) (text : String) (h : '@' ∉ text.toList) :
    shownText record text.toUTF8 = text := by
  simp [shownText, utf8Text, String.fromUTF8?, String.fromUTF8, text.isValidUTF8, fill_plain _ _ _ h, String.toUTF8]

end AlarmText
end LeanS7CommPlus
