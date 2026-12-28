import LeanS7.TagValue
import LeanS7CommPlus.TypedWrite

/-!
# Tag values

What s7commplus's `read_value` makes of one tag's raw bytes, and the bytes `write_value`
sends for a value (`s7commplus.values`, `decode` and `encode`), for every software datatype
they know. `integration/fuzz.py` compares both directions with s7commplus.

A value is a `Scalar` of s7-lean. Numbers and times are counts in the type's own unit: DATE in
days from 1990-01-01, TIME, TIME_OF_DAY and S5TIME in milliseconds, LTIME, LTOD and LDT in
nanoseconds. (s7commplus returns the nanosecond types as Python times cut to whole
microseconds; the count here is exact.) REAL and LREAL are their IEEE 754 bits, STRING its
Latin-1 bytes and WSTRING its UTF-16 code units.

* `encode_decode`: what is written reads back as the same value, for every type;
* `decode_strict`: the bytes of a strict type are the only ones that give their value. The
  others are BOOL (any non-zero byte is true), S5TIME (several time bases), DATE_AND_TIME (its
  weekday is not read) and the strings (their unused capacity);
* `encode_accepted`: the bytes of every value fit the PValue form `write_tags` sends them in, so
  a value the encoder accepts is never refused before it is sent;
* `decode_reencode`: a value read from the PLC can be written back.
-/

namespace LeanS7CommPlus.TagValues

open LeanS7 LeanS7.DateTime LeanS7.TagValue

/-! ## Codecs -/

/-- A conversion of one type. `declared` is the declared length of a STRING or WSTRING, which
    the other types ignore. -/
structure ValueCodec where
  /-- The number of bytes written. -/
  size : Nat → Nat
  /-- The declared lengths for which every value read can be written back. -/
  fits : Nat → Scalar → Prop
  decode : List UInt8 → Option Scalar
  encode : Nat → Scalar → Option (List UInt8)
  strict : Bool
  encode_length : ∀ n v b, encode n v = some b → b.length = size n
  decode_encode : ∀ n v b, encode n v = some b → decode b = some v
  reencode : ∀ n b v, decode b = some v → fits n v → ∃ b', encode n v = some b'
  canonical : strict = true → ∀ n b v, decode b = some v → encode n v = some b

/-- A type of fixed width with a codec from s7-lean. -/
def fixed (codec : Codec) : ValueCodec where
  size _ := codec.width
  fits _ _ := True
  decode := codec.decode
  encode _ := codec.encode
  strict := codec.strict
  encode_length _ := codec.encode_length
  decode_encode _ := codec.decode_encode
  reencode _ b v h _ := codec.reencode b v h
  canonical h _ := codec.canonical h

/-- BOOL: any byte but 0 is true, and true is written as 1. -/
def boolValue : ValueCodec where
  size _ := 1
  fits _ _ := True
  decode
    | [b] => some (.bool (b != 0))
    | _ => none
  encode
    | _, .bool b => some [if b then 1 else 0]
    | _, _ => none
  strict := false
  encode_length := by
    intro n v b h
    cases v <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h; rfl
  decode_encode := by
    intro n v b h
    cases v <;> simp only [reduceCtorEq, Option.some.injEq] at h
    rename_i x
    subst h; cases x <;> rfl
  reencode := by
    intro n b v h _
    match b, h with
    | [x], h => cases h; exact ⟨_, rfl⟩
  canonical := by intro h; cases h

/-! ## DATE_AND_TIME -/

/-- The day of the week, 1 for Sunday (Sakamoto's method, for a Gregorian date). -/
def weekdayOf (year month day : Nat) : Nat :=
  let y := if month < 3 then year - 1 else year
  (y + y / 4 - y / 100 + y / 400 + [0, 3, 2, 5, 0, 3, 5, 1, 4, 6, 2, 4].getD (month - 1) 0 + day) % 7 + 1

def withWeekday (v : Dt) : Dt := { v with weekday := weekdayOf v.year v.month v.day }

theorem weekdayOf_lt (year month day : Nat) : weekdayOf year month day < 16 := by
  unfold weekdayOf
  simp only
  generalize (_ + day : Nat) = x
  omega

theorem withWeekday_valid (v : Dt) (h : v.valid = true) : (withWeekday v).valid = true := by
  have := weekdayOf_lt v.year v.month v.day
  simp only [Dt.valid, Bool.and_eq_true] at h
  simp only [withWeekday, Dt.valid, Bool.and_eq_true]
  exact ⟨h.1, decide_eq_true this⟩

/-- DATE_AND_TIME. The weekday nibble is not read; the value has the date's own, and that is
    what is written. -/
def dateAndTimeValue : ValueCodec where
  size _ := 8
  fits _ _ := True
  decode b := (decodeDt b).map fun v => .dt (withWeekday v)
  encode
    | _, .dt v => if v.valid = true ∧ v.weekday = weekdayOf v.year v.month v.day then some (encodeDt v) else none
    | _, _ => none
  strict := false
  encode_length := by
    intro n v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · cases h; rfl
    · cases h
  decode_encode := by
    intro n v b h
    cases v <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hc
      cases h
      simp only [decodeDt_encodeDt _ hc.1, Option.map_some, withWeekday, ← hc.2]
    · cases h
  reencode := by
    intro n b v h _
    cases hd : decodeDt b with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.map_some, Option.some.injEq] at h
      subst h
      have hv := withWeekday_valid d (decodeDt_canonical b d hd).2
      exact ⟨_, by simp only [hv, true_and]; exact iteTrue rfl⟩
  canonical := by intro h; cases h

/-! ## Strings -/

/-- STRING: the maximum and the current length, then at least that many Latin-1 bytes. -/
def decodeString : List UInt8 → Option Scalar
  | m :: l :: rest =>
    if m.toNat ≤ 254 ∧ l.toNat ≤ m.toNat ∧ l.toNat ≤ rest.length then some (.chars (rest.take l.toNat)) else none
  | _ => none

/-- The declared length, the current one, the text and zeros up to the declared length. -/
def encodeString (declared : Nat) : Scalar → Option (List UInt8)
  | .chars c =>
    if 1 ≤ declared ∧ declared ≤ 254 ∧ c.length ≤ declared then
      some (UInt8.ofNat declared :: UInt8.ofNat c.length :: (c ++ List.replicate (declared - c.length) 0))
    else none
  | _ => none

def stringValue : ValueCodec where
  size n := 2 + n
  fits n v := 1 ≤ n ∧ n ≤ 254 ∧ ∀ c, v = .chars c → c.length ≤ n
  decode := decodeString
  encode := encodeString
  strict := false
  encode_length := by
    intro n v b h
    cases v <;> simp only [encodeString, reduceCtorEq] at h
    split at h
    · rename_i hc; cases h; simp; omega
    · cases h
  decode_encode := by
    intro n v b h
    cases v <;> simp only [encodeString, reduceCtorEq] at h
    rename_i c
    split at h
    · rename_i hc
      cases h
      have h1 : (UInt8.ofNat n).toNat = n := by simp only [UInt8.toNat_ofNat']; omega
      have h2 : (UInt8.ofNat c.length).toNat = c.length := by simp only [UInt8.toNat_ofNat']; omega
      simp only [decodeString, h1, h2]
      rw [iteTrue ⟨hc.2.1, hc.2.2, by simp⟩]
      simp
    · cases h
  reencode := by
    intro n b v h hf
    match b, h with
    | m :: l :: rest, h =>
      simp only [decodeString] at h
      split at h
      · cases h
        exact ⟨_, by simp only [encodeString]; exact iteTrue ⟨hf.1, hf.2.1, hf.2.2 _ rfl⟩⟩
      · cases h
  canonical := by intro h; cases h

/-- Valid UTF-16: every high surrogate is followed by a low one, and no low one stands alone. -/
def validUtf16 : List Nat → Bool
  | [] => true
  | u :: rest =>
    if u < 0xD800 ∨ 0xDFFF < u then validUtf16 rest
    else match rest with
      | low :: rest => decide (u < 0xDC00 ∧ 0xDC00 ≤ low ∧ low ≤ 0xDFFF) && validUtf16 rest
      | [] => false

/-- WSTRING: the maximum and the current length in code units, then at least that many. -/
def decodeWString : List UInt8 → Option Scalar
  | m1 :: m2 :: l1 :: l2 :: rest =>
    let maximum := beVal [m1, m2]
    let length := beVal [l1, l2]
    let text := units (rest.take (2 * length))
    if maximum ≤ 16382 ∧ length ≤ maximum ∧ 2 * length ≤ rest.length ∧ validUtf16 text then some (.wchars text)
    else none
  | _ => none

def encodeWString (declared : Nat) : Scalar → Option (List UInt8)
  | .wchars us =>
    if 1 ≤ declared ∧ declared ≤ 16382 ∧ us.length ≤ declared ∧ validUtf16 us ∧ us.all (· < 65536) then
      some (beN 2 declared ++ beN 2 us.length ++ us.flatMap (beN 2) ++ List.replicate (2 * (declared - us.length)) 0)
    else none
  | _ => none

theorem beN_two (n : Nat) (h : n < 65536) :
    ∃ a b, beN 2 n = [a, b] ∧ beVal [a, b] = n := by
  refine ⟨UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256), by simp [beN], ?_⟩
  have e : beN 2 n = [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by simp [beN]
  rw [← e, beVal_beN]
  exact Nat.mod_eq_of_lt (by simpa using h)

def wstringValue : ValueCodec where
  size n := 4 + 2 * n
  fits n v := 1 ≤ n ∧ n ≤ 16382 ∧ ∀ us, v = .wchars us → us.length ≤ n
  decode := decodeWString
  encode := encodeWString
  strict := false
  encode_length := by
    intro n v b h
    cases v <;> simp only [encodeWString, reduceCtorEq] at h
    split at h
    · rename_i hc; cases h
      simp only [List.length_append, beN_length, flatMap_beN_length, List.length_replicate]; omega
    · cases h
  decode_encode := by
    intro n v b h
    cases v <;> simp only [encodeWString, reduceCtorEq] at h
    rename_i us
    split at h
    · rename_i hc
      obtain ⟨-, hn, hlen, hutf, hall⟩ := hc
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      cases h
      obtain ⟨a, b, e1, v1⟩ := beN_two n (by omega)
      obtain ⟨c, d, e2, v2⟩ := beN_two us.length (by omega)
      have ht : (us.flatMap (beN 2) ++ List.replicate (2 * (n - us.length)) 0).take (2 * us.length) =
          us.flatMap (beN 2) := List.take_left' (flatMap_beN_length us)
      rw [e1, e2]
      simp only [List.cons_append, List.nil_append, decodeWString, v1, v2, ht, units_flatMap us hall]
      exact iteTrue ⟨hn, hlen, by rw [List.length_append, flatMap_beN_length]; omega, hutf⟩
    · cases h
  reencode := by
    intro n b v h hf
    match b, h with
    | m1 :: m2 :: l1 :: l2 :: rest, h =>
      simp only [decodeWString] at h
      split at h
      · rename_i hc
        cases h
        have hall : (units (rest.take (2 * beVal [l1, l2]))).all (· < 65536) = true := by
          simp only [List.all_eq_true, decide_eq_true_eq]
          exact units_lt _
        exact ⟨_, by
          simp only [encodeWString]
          exact iteTrue ⟨hf.1, hf.2.1, hf.2.2 _ rfl, hc.2.2.2, hall⟩⟩
      · cases h
  canonical := by intro h; cases h

/-! ## The types -/

/-- The conversions, one for each way s7commplus reads a type. -/
inductive ValueKind where
  | bool
  | unsigned (bytes : Nat)
  | signed (bytes : Nat)
  | wchar
  | string
  | wstring
  | date
  | timeOfDay
  | s5time
  | ltod
  | ldt
  | dateAndTime
  deriving DecidableEq, Repr

/-- The conversion of a software datatype (`values._FORMATS` and the branches of `_decode`);
    REAL and LREAL are read as bits, a CHAR as its Latin-1 code, TIME and LTIME as signed
    counts. `none`: `read_value` gives the raw bytes and `write_value` refuses. -/
def valueKind (softdatatype : UInt8) : Option ValueKind :=
  match softdatatype with
  | 1 | 40 => some .bool
  | 2 | 3 | 52 | 200 => some (.unsigned 1)
  | 55 => some (.signed 1)
  | 4 | 53 | 144 | 145 | 146 | 147 | 148 | 149 | 150 | 151 | 152 | 153 | 154 | 155 | 156 | 168 | 169 | 170 | 173 | 174
  | 175 | 208 | 209 | 210 => some (.unsigned 2)
  | 5 | 160 | 161 | 162 | 163 | 164 | 192 | 193 | 195 | 196 | 197 => some (.signed 2)
  | 6 | 8 | 54 | 128 | 129 | 130 | 134 | 171 | 201 => some (.unsigned 4)
  | 7 | 11 => some (.signed 4)
  | 48 | 49 | 51 => some (.unsigned 8)
  | 50 | 64 => some (.signed 8)
  | 9 => some .date
  | 10 => some .timeOfDay
  | 12 => some .s5time
  | 14 => some .dateAndTime
  | 19 => some .string
  | 61 => some .wchar
  | 62 => some .wstring
  | 65 => some .ltod
  | 66 => some .ldt
  | _ => none

def ValueKind.codec : ValueKind → ValueCodec
  | .bool => boolValue
  | .unsigned bytes => fixed (natCodec bytes fun _ => true)
  | .signed bytes => fixed (intCodec bytes)
  | .wchar => fixed (natCodec 2 notSurrogate)
  | .string => stringValue
  | .wstring => wstringValue
  | .date => fixed (natCodec 2 (· ≤ dateMaxDays))
  | .timeOfDay => fixed (natCodec 4 (· ≤ todMaxMs))
  | .s5time => fixed s5Codec
  | .ltod => fixed (natCodec 8 (· ≤ ltodMaxNs))
  | .ldt => fixed (natCodec 8 (· ≤ ldtMaxNs))
  | .dateAndTime => dateAndTimeValue

/-- The value of a tag's raw bytes; `none` where `read_value` returns the bytes themselves. -/
def decodeTagValue (softdatatype : UInt8) (raw : List UInt8) : Option Scalar :=
  (valueKind softdatatype).bind fun kind => kind.codec.decode raw

/-- The raw bytes of a value for a tag, or `none` where `write_value` raises. -/
def encodeTagValue (softdatatype : UInt8) (declared : Nat) (value : Scalar) : Option (List UInt8) :=
  (valueKind softdatatype).bind fun kind => kind.codec.encode declared value

/-! ## What holds for every type -/

/-- What is written reads back as the same value. -/
theorem encode_decode (softdatatype : UInt8) (declared : Nat) (value : Scalar) (raw : List UInt8)
    (h : encodeTagValue softdatatype declared value = some raw) : decodeTagValue softdatatype raw = some value := by
  simp only [encodeTagValue, Option.bind_eq_some_iff] at h
  obtain ⟨kind, hk, h⟩ := h
  simp only [decodeTagValue, hk, Option.bind_some]
  exact kind.codec.decode_encode _ _ _ h

/-- Two values of a tag are never written as the same bytes. -/
theorem encode_injective (softdatatype : UInt8) (n m : Nat) (a b : Scalar) (raw : List UInt8)
    (ha : encodeTagValue softdatatype n a = some raw) (hb : encodeTagValue softdatatype m b = some raw) : a = b := by
  have h1 := encode_decode _ _ _ _ ha
  rw [encode_decode _ _ _ _ hb] at h1
  exact (Option.some.inj h1).symm

/-- A STRING's text survives being written, whatever its declared length. -/
theorem decodeString_encodeString (declared : Nat) (value : Scalar) (raw : List UInt8)
    (h : encodeString declared value = some raw) : decodeString raw = some value :=
  stringValue.decode_encode declared value raw h

/-- So does a WSTRING's, surrogate pairs included. -/
theorem decodeWString_encodeWString (declared : Nat) (value : Scalar) (raw : List UInt8)
    (h : encodeWString declared value = some raw) : decodeWString raw = some value :=
  wstringValue.decode_encode declared value raw h

/-- The kinds whose bytes are determined by their value. -/
def ValueKind.strict : ValueKind → Bool
  | .bool | .s5time | .dateAndTime | .string | .wstring => false
  | _ => true

/-- Reading and writing back a value of a strict type gives the same bytes. -/
theorem decode_strict (softdatatype : UInt8) (kind : ValueKind) (hk : valueKind softdatatype = some kind)
    (hs : kind.strict = true) (declared : Nat) (raw : List UInt8) (value : Scalar)
    (h : decodeTagValue softdatatype raw = some value) : encodeTagValue softdatatype declared value = some raw := by
  simp only [decodeTagValue, hk, Option.bind_some] at h
  simp only [encodeTagValue, hk, Option.bind_some]
  refine kind.codec.canonical ?_ _ _ _ h
  cases kind <;> first | rfl | simp [ValueKind.strict] at hs

/-- A value read from the PLC can be written back; a STRING or WSTRING if its text fits the
    declared length. -/
theorem decode_reencode (softdatatype : UInt8) (kind : ValueKind) (hk : valueKind softdatatype = some kind)
    (declared : Nat) (raw : List UInt8) (value : Scalar) (h : decodeTagValue softdatatype raw = some value)
    (hfits : kind.codec.fits declared value) : ∃ raw', encodeTagValue softdatatype declared value = some raw' := by
  simp only [decodeTagValue, hk, Option.bind_some] at h
  simp only [encodeTagValue, hk, Option.bind_some]
  exact kind.codec.reencode _ _ _ h hfits

/-! ## The written bytes fit their wire form -/

/-- The bytes of a scalar PValue datatype `typedScalar` reads. -/
def scalarSize (datatype : UInt8) : Option Nat :=
  match datatype with
  | 0x01 | 0x02 | 0x0a | 0x06 => some 1
  | 0x03 | 0x0b | 0x07 => some 2
  | 0x04 | 0x0c | 0x08 | 0x0e => some 4
  | 0x05 | 0x0d | 0x09 | 0x0f | 0x10 | 0x11 => some 8
  | _ => none

/-- The size of a kind's bytes, for the kinds that are not strings. -/
def ValueKind.fixedSize : ValueKind → Option Nat
  | .bool => some 1
  | .unsigned bytes | .signed bytes => some bytes
  | .wchar | .date | .s5time => some 2
  | .timeOfDay => some 4
  | .ltod | .ldt | .dateAndTime => some 8
  | .string | .wstring => none

/-- Whether a type's write form takes the bytes of its kind. -/
def formAccepts : Option ValueKind → Option WriteForm → Bool
  | none, _ => true
  | some kind, some (.scalar datatype) => kind.fixedSize.isSome && kind.fixedSize == scalarSize datatype
  | some .string, some (.array element) | some .dateAndTime, some (.array element) => arrayElementSize element == 1
  | some .wstring, some (.array element) => arrayElementSize element == 2
  | _, _ => false

theorem formAccepts_all :
    (List.range 256).all (fun n => formAccepts (valueKind (UInt8.ofNat n)) (writeForm (UInt8.ofNat n))) = true := by
  decide +kernel

theorem formAccepts_valueKind (softdatatype : UInt8) :
    formAccepts (valueKind softdatatype) (writeForm softdatatype) = true := by
  have h := List.all_eq_true.mp formAccepts_all softdatatype.toNat (List.mem_range.mpr softdatatype.toNat_lt)
  simpa [UInt8.ofNat_toNat] using h

theorem codec_size (kind : ValueKind) (size : Nat) (h : kind.fixedSize = some size) (n : Nat) :
    kind.codec.size n = size := by
  cases kind <;> simp only [ValueKind.fixedSize, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem readUInt8_exactly (data : ByteArray) (h : data.size = 1) :
    ∃ v, readExactly Cursor.readUInt8 data = .ok v := by
  simp [readExactly, Cursor.readUInt8, Cursor.finish, h, bind, Except.bind, pure, Except.pure]

theorem readUInt16_exactly (data : ByteArray) (h : data.size = 2) :
    ∃ v, readExactly Cursor.readUInt16BE data = .ok v := by
  simp only [readExactly]
  rw [Cursor.readUInt16BE_of_available _ (by simp only; omega)]
  simp [Cursor.finish, h, bind, Except.bind, pure, Except.pure]

theorem readUInt32_exactly (data : ByteArray) (h : data.size = 4) :
    ∃ v, readExactly Cursor.readUInt32BE data = .ok v := by
  simp only [readExactly]
  rw [Cursor.readUInt32BE_of_available _ (by simp only; omega)]
  simp [Cursor.finish, h, bind, Except.bind, pure, Except.pure]

theorem readUInt64_exactly (data : ByteArray) (h : data.size = 8) :
    ∃ v, readExactly Cursor.readUInt64BE data = .ok v := by
  simp only [readExactly]
  rw [Cursor.readUInt64BE_of_available _ (by simp only; omega)]
  simp [Cursor.finish, h, bind, Except.bind, pure, Except.pure]

/-- Bytes of a datatype's size are a value of it. -/
theorem typedScalar_ok (datatype : UInt8) (data : ByteArray) (h : scalarSize datatype = some data.size) :
    ∃ value, typedScalar datatype data = .ok value := by
  unfold scalarSize at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals first
    | (obtain ⟨v, hv⟩ := readUInt8_exactly data h.symm; simp [typedScalar, hv, Functor.map, Except.map]; done)
    | (obtain ⟨v, hv⟩ := readUInt16_exactly data h.symm; simp [typedScalar, hv, Functor.map, Except.map]; done)
    | (obtain ⟨v, hv⟩ := readUInt32_exactly data h.symm; simp [typedScalar, hv, Functor.map, Except.map]; done)
    | (obtain ⟨v, hv⟩ := readUInt64_exactly data h.symm; simp [typedScalar, hv, Functor.map, Except.map]; done)

/-- What `write_value` encodes is always a value `write_tags` can send: the type has a write
    form, the bytes fit it, and the value sent holds exactly those bytes. -/
theorem encode_accepted (softdatatype : UInt8) (declared : Nat) (value : Scalar) (raw : List UInt8)
    (h : encodeTagValue softdatatype declared value = some raw) :
    ∃ form sent, writeForm softdatatype = some form ∧ typedValue form (bytes raw.toArray) = .ok sent ∧
      sent.rawBytes = bytes raw.toArray := by
  have haccept := formAccepts_valueKind softdatatype
  simp only [encodeTagValue, Option.bind_eq_some_iff] at h
  obtain ⟨kind, hk, h⟩ := h
  have hlen := kind.codec.encode_length _ _ _ h
  have hsize : (bytes raw.toArray).size = raw.length := by simp [bytes_size]
  rw [hk] at haccept
  suffices hs : ∃ form sent, writeForm softdatatype = some form ∧ typedValue form (bytes raw.toArray) = .ok sent by
    obtain ⟨form, sent, h1, h2⟩ := hs
    exact ⟨form, sent, h1, h2, (typedValue_spec _ _ _ h2).2⟩
  cases hw : writeForm softdatatype with
  | none => cases kind <;> simp [hw, formAccepts] at haccept
  | some form =>
    rw [hw] at haccept
    cases form with
    | scalar datatype =>
      simp only [formAccepts, Bool.and_eq_true, beq_iff_eq] at haccept
      obtain ⟨size, hf⟩ := Option.isSome_iff_exists.mp haccept.1
      have hd : scalarSize datatype = some (bytes raw.toArray).size := by
        rw [← haccept.2, hf, hsize, hlen, codec_size kind size hf]
      obtain ⟨sent, hs⟩ := typedScalar_ok datatype _ hd
      exact ⟨_, .scalar sent, rfl, by simp [typedValue, hs, Functor.map, Except.map]⟩
    | array element =>
      have hfit : arrayElementSize element ≠ 0 ∧ (bytes raw.toArray).size % arrayElementSize element = 0 := by
        rw [hsize, hlen]
        cases kind <;> simp only [formAccepts, beq_iff_eq, Bool.false_eq_true] at haccept <;>
          rw [haccept] <;> refine ⟨by decide, ?_⟩
        · exact Nat.mod_one _
        · show (4 + 2 * declared) % 2 = 0; omega
        · exact Nat.mod_one _
      exact ⟨_, .array element (bytes raw.toArray), rfl, by simp only [typedValue]; exact ite_eq_left_iff.mpr (absurd hfit)⟩

end LeanS7CommPlus.TagValues
