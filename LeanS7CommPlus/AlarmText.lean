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

/-- A token after its `@`: the index's digits, the format with its `%`, and what follows the
    closing `@`. -/
def token (text : List Char) : Option (List Char × List Char × List Char) :=
  let digits := text.takeWhile isDigit
  match text.dropWhile isDigit with
  | '%' :: rest =>
    let format := rest.takeWhile (· != '@')
    match rest.dropWhile (· != '@') with
    | '@' :: after => if digits = [] ∨ 9 < digits.length ∨ format = [] then none else some (digits, '%' :: format, after)
    | _ => none
  | _ => none

theorem token_text {text digits format after : List Char} (h : token text = some (digits, format, after)) :
    text = digits ++ format ++ '@' :: after := by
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
        rw [hrest] at h₁
        rw [hafter] at h₂
        simp only [List.append_assoc, List.cons_append]
        rw [h₂]
        exact h₁.symm
    · cases h
  · cases h

/-- What a token becomes: the value in its format, or the token itself. -/
def replacement (values : List (UInt32 × List UInt8)) (digits format : List Char) : List Char :=
  let shown := do
    let (root, bytes) ← values[number digits]?
    formatValue format (← decodeAssociated root bytes)
  shown.getD ('@' :: digits ++ format ++ ['@'])

/-- A text with its tokens filled in, from left to right. -/
def fill (values : List (UInt32 × List UInt8)) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c = '@' then
      match h : token rest with
      | some (digits, format, after) => replacement values digits format ++ fill values after
      | none => c :: fill values rest
    else c :: fill values rest
termination_by text => text.length
decreasing_by
  · have := congrArg List.length (token_text h)
    simp at this ⊢
    omega
  · simp
  · simp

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

/-- One text of an alarm with its tokens filled in (s7commplus `_alarm_texts`). -/
def shownText (record : AlarmRecord) (raw : ByteArray) : String :=
  String.ofList (fill (record.associated.map fun (root, data) => (root, data.toList)) (utf8Text raw))

/-- The texts of an alarm in one language, as s7commplus's `AlarmText` holds them. -/
structure ShownTexts where
  languageId : Nat
  infoText : String
  alarmText : String
  additionalTexts : List String
  deriving BEq, DecidableEq, Repr

/-- The texts of an alarm in the languages asked for, or in every language sent. -/
def shownTexts (record : AlarmRecord) (languages : Option (List Nat) := none) : List ShownTexts :=
  (record.texts.filter fun t => languages.all (·.contains t.languageId)).map fun t =>
    { languageId := t.languageId, infoText := shownText record t.infoText, alarmText := shownText record t.alarmText,
      additionalTexts := t.additionalTexts.map (shownText record) }

/-! ## Theorems -/

/-- A text without `@` stays as it is. -/
theorem fill_plain (values : List (UInt32 × List UInt8)) (text : List Char) (h : '@' ∉ text) :
    fill values text = text := by
  induction text with
  | nil => simp [fill]
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    rw [fill, ite_eq_right (Ne.symm h.1), ih h.2]

theorem fill_append_plain (values : List (UInt32 × List UInt8)) (before text : List Char) (h : '@' ∉ before) :
    fill values (before ++ text) = before ++ fill values text := by
  induction before with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, fill, ite_eq_right (Ne.symm h.1), ih h.2, List.cons_append]

theorem token_of (digits format after : List Char) (hd : digits.all isDigit = true) (hne : digits ≠ [])
    (hlen : digits.length ≤ 9) (hf : format ≠ []) (hat : '@' ∉ format) :
    token (digits ++ '%' :: format ++ '@' :: after) = some (digits, '%' :: format, after) := by
  have hd' : ∀ c ∈ digits, isDigit c = true := List.all_eq_true.mp hd
  have hf' : ∀ c ∈ format, (c != '@') = true := by
    intro c hc
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact hat hc
  have hp : isDigit '%' = false := by decide
  unfold token
  rw [List.append_assoc]
  simp only [List.takeWhile_append_of_pos hd', List.dropWhile_append_of_pos hd', List.cons_append,
    List.takeWhile_cons, List.dropWhile_cons, hp, Bool.false_eq_true, ite_false, List.append_nil]
  simp only [List.takeWhile_append_of_pos hf', List.dropWhile_append_of_pos hf', List.takeWhile_cons,
    List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, List.append_nil]
  rw [ite_eq_right]
  simp only [hne, hf, or_false, false_or]
  omega

/-- A token is replaced by its value in its format, and the texts around it are filled on
    their own. -/
theorem fill_token (values : List (UInt32 × List UInt8)) (before digits format after : List Char)
    (hb : '@' ∉ before) (hd : digits.all isDigit = true) (hne : digits ≠ []) (hlen : digits.length ≤ 9)
    (hf : format ≠ []) (hat : '@' ∉ format) :
    fill values (before ++ '@' :: (digits ++ '%' :: format ++ '@' :: after)) =
      before ++ replacement values digits ('%' :: format) ++ fill values after := by
  rw [fill_append_plain _ _ _ hb, fill, ite_eq_left rfl]
  have ht := token_of digits format after hd hne hlen hf hat
  split
  · rename_i d f a h
    rw [ht] at h
    cases h
    simp
  · rename_i h
    rw [ht] at h
    cases h

/-- A token stays when there is no such value. -/
theorem replacement_missing (values : List (UInt32 × List UInt8)) (digits format : List Char)
    (h : values.length ≤ number digits) :
    replacement values digits format = '@' :: digits ++ format ++ ['@'] := by
  simp [replacement, List.getElem?_eq_none h]

/-- Otherwise it is the value in the token's format, when both can be read. -/
theorem replacement_shown {values : List (UInt32 × List UInt8)} {digits format shown : List Char}
    {root : UInt32} {bytes : List UInt8} {value : Shown} (hv : values[number digits]? = some (root, bytes))
    (hd : decodeAssociated root bytes = some value) (hf : formatValue format value = some shown) :
    replacement values digits format = shown := by
  simp [replacement, hv, hd, hf]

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
  simp [shownText, utf8Text, String.fromUTF8?, String.fromUTF8, text.isValidUTF8, fill_plain _ _ h, String.toUTF8]

end AlarmText
end LeanS7CommPlus
