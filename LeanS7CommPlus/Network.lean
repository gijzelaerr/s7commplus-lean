import LeanS7CommPlus.BlockProperties
import LeanS7CommPlus.ProgramComments

/-!
# Station name and network parameters

What s7commplus's `network` module reads (issue gijzelaerr/s7commplus-python#298): the
station name, which is attribute 233 of the CPU object (relation id 0x30), and the network
parameters of the PROFINET interface X1, which are attribute 3586 of relation id 0x4D.

Attribute 3586 is a sparse array of BLOBs, each one record: a type and a length (UInt16
each) and that many bytes.

- Record 4097 has type 0x3000 and 16 bytes: `01 00 00 00`, then the IP address, the subnet
  mask and the router.
- Record 4100 has type 0xA201: `01 00 00 00`, the length of the PROFINET device name
  (UInt16), two bytes sent as zero and not checked, the ASCII name, and zeros up to four
  bytes.
- Records with other keys are skipped, and an answer without record 4097 is refused.

The layouts are controller evidence: read-only EXPLOREs of a CPU 1211C FW V4.7, a CPU
1512SP F-1 PN FW V1.8.4, a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW V4.1.6. Which
of the attributes 3586, 3587 and 3588 is the active setting is not known.

`parameters_records` proves that the records of any parameters read back as them, and
`parametersOf_ok` that whatever is accepted comes from an IP record of exactly that layout
and, if a name is reported, from a name record of exactly that layout.
-/

namespace LeanS7CommPlus
namespace Network

/-- The CPU object, which names the station, and its name attribute. -/
def stationId : UInt32 := 0x30
def stationNameAttribute : UInt32 := 233

/-- The network parameters of the PROFINET interface X1 and the attribute with its records. -/
def parametersId : UInt32 := 0x4D
def parametersAttribute : UInt32 := 3586

def ipRecordKey : UInt32 := 4097
def nameRecordKey : UInt32 := 4100

/-- An IPv4 address, its first byte first. -/
structure Address where
  a : UInt8
  b : UInt8
  c : UInt8
  d : UInt8
  deriving BEq, DecidableEq, Repr

def Address.bytes (x : Address) : List UInt8 := [x.a, x.b, x.c, x.d]

def Address.text (x : Address) : String := s!"{x.a.toNat}.{x.b.toNat}.{x.c.toNat}.{x.d.toNat}"

/-- The interface's settings; `deviceName` is the ASCII bytes of the PROFINET device name, or
    `none` when the controller sent no name record. -/
structure Parameters where
  address : Address
  mask : Address
  router : Address
  deviceName : Option (List UInt8)
  deriving BEq, DecidableEq, Repr

/-! ## Records -/

/-- The type, the length 16 and the prefix of an IP record. -/
def ipHeader : List UInt8 := [0x30, 0x00, 0x00, 0x10, 0x01, 0x00, 0x00, 0x00]

def encodeIpRecord (address mask router : Address) : List UInt8 :=
  ipHeader ++ address.bytes ++ mask.bytes ++ router.bytes

def decodeIpRecord (record : List UInt8) : Option (Address × Address × Address) :=
  if record.take 8 = ipHeader then
    match record.drop 8 with
    | [a, b, c, d, e, f, g, h, i, j, k, l] => some (⟨a, b, c, d⟩, ⟨e, f, g, h⟩, ⟨i, j, k, l⟩)
    | _ => none
  else none

/-- A UInt16 as its two bytes, and back. -/
def high (n : Nat) : UInt8 := UInt8.ofNat (n / 256)
def low (n : Nat) : UInt8 := UInt8.ofNat n
def word (h l : UInt8) : Nat := h.toNat * 256 + l.toNat

/-- A name record holding `name` and `padding` zeros. -/
def nameRecord (reserved₁ reserved₂ : UInt8) (name : List UInt8) (padding : Nat) : List UInt8 :=
  let length := 8 + name.length + padding
  [0xA2, 0x01, high length, low length, 0x01, 0x00, 0x00, 0x00, high name.length, low name.length,
    reserved₁, reserved₂] ++ name ++ List.replicate padding 0

/-- A name record as a controller sends it: the name padded with zeros to four bytes. -/
def encodeNameRecord (name : List UInt8) : List UInt8 :=
  nameRecord 0 0 name ((4 - name.length % 4) % 4)

def isAscii (name : List UInt8) : Bool := name.all (· < 128)

def decodeNameRecord : List UInt8 → Option (List UInt8)
  | t₁ :: t₂ :: l₁ :: l₂ :: p₁ :: p₂ :: p₃ :: p₄ :: s₁ :: s₂ :: _ :: _ :: body =>
    let size := word s₁ s₂
    if [t₁, t₂, p₁, p₂, p₃, p₄] = [0xA2, 0x01, 0x01, 0x00, 0x00, 0x00] ∧ word l₁ l₂ = 8 + body.length ∧
        size ≤ body.length ∧ (body.drop size).all (· == 0) ∧ isAscii (body.take size) then
      some (body.take size)
    else none
  | _ => none

/-- The record with this key, as its bytes. -/
def recordOf (entries : List (UInt32 × List UInt8)) (key : UInt32) : Option (List UInt8) :=
  (entries.find? (·.1 == key)).map (·.2)

/-- The device name in the records: none without a name record, refused in a malformed one. -/
def deviceNameOf (entries : List (UInt32 × List UInt8)) : Except String (Option (List UInt8)) :=
  match recordOf entries nameRecordKey with
  | none => .ok none
  | some record => match decodeNameRecord record with
    | some name => .ok (some name)
    | none => .error "network parameters: malformed name record"

/-- The parameters in the records (s7commplus `decode_network_parameter_records`). -/
def parametersOf (entries : List (UInt32 × List UInt8)) : Except String Parameters :=
  match recordOf entries ipRecordKey with
  | none => .error "network parameters: no IP record"
  | some record => match decodeIpRecord record, deviceNameOf entries with
    | none, _ => .error "network parameters: malformed IP record"
    | _, .error message => .error message
    | some (address, mask, router), .ok deviceName => .ok { address, mask, router, deviceName }

/-- The records of the parameters (s7commplus `encode_network_parameter_records`). -/
def recordsOf (p : Parameters) : List (UInt32 × List UInt8) :=
  (ipRecordKey, encodeIpRecord p.address p.mask p.router) ::
    match p.deviceName with
    | none => []
    | some name => [(nameRecordKey, encodeNameRecord name)]

/-! ## Replies -/

/-- The station name in the reply to an EXPLORE of the CPU object; `none` when the object does
    not carry it (s7commplus `parse_station_name`). It is read as every object name is:
    UTF-16BE when it holds a zero byte, else UTF-8, else one character per byte. -/
def stationName (items : List Item) : Except String (Option String) :=
  match objectAttributes stationId items with
  | none => .error "EXPLORE reply holds no CPU object"
  | some (_, attributes) =>
    .ok ((attributeValue attributes stationNameAttribute).map fun value => Comments.objectName value.rawBytes)

/-- The network parameters in the reply to an EXPLORE of the interface (s7commplus
    `parse_network_parameters`). -/
def networkParameters (items : List Item) : Except String Parameters :=
  match objectAttributes parametersId items with
  | none => .error "EXPLORE reply holds no network parameters object"
  | some (_, attributes) => match attributeValue attributes parametersAttribute with
    | some (.sparse datatype entries) =>
      if datatype = DataType.blob then
        parametersOf (entries.map fun (key, value) => (key, value.rawBytes.toList))
      else .error "network parameters: not BLOBs"
    | _ => .error "EXPLORE reply does not carry the network parameters (attribute 3586)"

/-! ## Theorems -/

theorem word_high_low {n : Nat} (h : n < 65536) : word (high n) (low n) = n := by
  simp only [word, high, low, UInt8.toNat_ofNat']
  omega

theorem high_low_word (h l : UInt8) : high (word h l) = h ∧ low (word h l) = l := by
  have := h.toNat_lt; have := l.toNat_lt
  constructor <;> apply UInt8.toNat_inj.mp <;> simp only [word, high, low, UInt8.toNat_ofNat'] <;> omega

theorem decodeIpRecord_encode (address mask router : Address) :
    decodeIpRecord (encodeIpRecord address mask router) = some (address, mask, router) := by
  simp [decodeIpRecord, encodeIpRecord, ipHeader, Address.bytes]

/-- An accepted IP record is exactly the encoding of its addresses. -/
theorem decodeIpRecord_canonical {record : List UInt8} {address mask router : Address}
    (h : decodeIpRecord record = some (address, mask, router)) :
    record = encodeIpRecord address mask router := by
  unfold decodeIpRecord at h
  split at h
  · rename_i htake
    split at h
    · rename_i hdrop
      cases h
      rw [← List.take_append_drop 8 record, htake, hdrop]
      rfl
    · cases h
  · cases h

/-- A name record reads back as its name, whatever its reserved bytes and padding. -/
theorem decodeNameRecord_nameRecord (r₁ r₂ : UInt8) (name : List UInt8) (padding : Nat)
    (hascii : isAscii name = true) (hsize : 8 + name.length + padding < 65536) :
    decodeNameRecord (nameRecord r₁ r₂ name padding) = some name := by
  have h₁ : word (high name.length) (low name.length) = name.length := word_high_low (by omega)
  have h₂ := word_high_low hsize
  rw [Nat.add_assoc] at h₂
  simp [decodeNameRecord, nameRecord, h₁, h₂, hascii, Nat.add_assoc]

/-- An accepted name record is the name's record, up to the two reserved bytes and the number
    of zeros after the name. -/
theorem decodeNameRecord_canonical {record name : List UInt8} (h : decodeNameRecord record = some name) :
    isAscii name = true ∧ ∃ r₁ r₂ padding, record = nameRecord r₁ r₂ name padding := by
  unfold decodeNameRecord at h
  split at h
  · rename_i t₁ t₂ l₁ l₂ p₁ p₂ p₃ p₄ s₁ s₂ r₁ r₂ body
    simp only at h
    split at h
    · rename_i hc
      obtain ⟨hheader, hlength, hsize, hzero, hascii⟩ := hc
      cases h
      refine ⟨hascii, r₁, r₂, body.length - word s₁ s₂, ?_⟩
      simp only [List.cons.injEq, and_true] at hheader
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hheader
      have hz : body.drop (word s₁ s₂) = List.replicate (body.length - word s₁ s₂) 0 := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        simpa using List.all_eq_true.mp hzero b hb
      have ht : (body.take (word s₁ s₂)).length = word s₁ s₂ := by simp; omega
      have hl : 8 + word s₁ s₂ + (body.length - word s₁ s₂) = word l₁ l₂ := by omega
      simp only [nameRecord, ht, hl, (high_low_word _ _).1, (high_low_word _ _).2, ← hz]
      simp
    · cases h
  · cases h

/-- The records of any parameters read back as those parameters, when the name is ASCII and
    fits its record. -/
theorem parameters_records (p : Parameters)
    (hname : ∀ name, p.deviceName = some name → isAscii name = true ∧ name.length < 65520) :
    parametersOf (recordsOf p) = .ok p := by
  obtain ⟨address, mask, router, deviceName⟩ := p
  cases deviceName with
  | none => simp [parametersOf, recordsOf, recordOf, deviceNameOf, ipRecordKey, nameRecordKey, decodeIpRecord_encode]
  | some name =>
    obtain ⟨hascii, hsize⟩ := hname name rfl
    have hn := decodeNameRecord_nameRecord 0 0 name ((4 - name.length % 4) % 4) hascii (by omega)
    simp [parametersOf, recordsOf, recordOf, deviceNameOf, ipRecordKey, nameRecordKey, decodeIpRecord_encode,
      encodeNameRecord, hn]

theorem recordOf_mem {entries : List (UInt32 × List UInt8)} {key : UInt32} {record : List UInt8}
    (h : recordOf entries key = some record) : (key, record) ∈ entries := by
  simp only [recordOf, Option.map_eq_some_iff] at h
  obtain ⟨⟨key', record'⟩, hf, rfl⟩ := h
  have hk := List.find?_some hf
  simp only [beq_iff_eq] at hk
  exact hk ▸ List.mem_of_find?_eq_some hf

/-- Whatever is accepted was sent: the addresses are those of an IP record of exactly the
    known layout, a name is that of a name record of the known layout, and no name is reported
    only when no name record was sent. -/
theorem parametersOf_ok {entries : List (UInt32 × List UInt8)} {p : Parameters}
    (h : parametersOf entries = .ok p) :
    (ipRecordKey, encodeIpRecord p.address p.mask p.router) ∈ entries ∧
      match p.deviceName with
      | none => ∀ record, (nameRecordKey, record) ∉ entries
      | some name => isAscii name = true ∧
          ∃ r₁ r₂ padding, (nameRecordKey, nameRecord r₁ r₂ name padding) ∈ entries := by
  unfold parametersOf at h
  split at h
  · cases h
  · rename_i record hrecord
    split at h
    · cases h
    · cases h
    · rename_i address mask router deviceName hip hname
      cases h
      refine ⟨decodeIpRecord_canonical hip ▸ recordOf_mem hrecord, ?_⟩
      unfold deviceNameOf at hname
      split at hname
      · rename_i hnone
        cases hname
        intro record hmem
        simp only [recordOf, Option.map_eq_none_iff, List.find?_eq_none] at hnone
        exact hnone _ hmem (by simp)
      · rename_i nameBytes hsome
        split at hname
        · rename_i name hdecoded
          cases hname
          obtain ⟨hascii, r₁, r₂, padding, rfl⟩ := decodeNameRecord_canonical hdecoded
          exact ⟨hascii, r₁, r₂, padding, recordOf_mem hsome⟩
        · cases hname

/-- The station name of a CPU object with these attributes, whatever follows it. -/
theorem stationName_object (classId classFlags attributeId attributeFlags : UInt32)
    (attributes : List (UInt32 × Value)) (rest : List Item) :
    stationName (.objectStart stationId classId classFlags attributeId attributeFlags ::
        attributeItems attributes ++ .objectEnd :: rest) =
      .ok ((attributeValue attributes stationNameAttribute).map fun value => Comments.objectName value.rawBytes) := by
  unfold stationName
  rw [objectAttributes_block]

/-- The interface object with the records of some parameters reads back as them, whatever
    other attributes come after the records and whatever follows the object. -/
theorem networkParameters_object (classId classFlags attributeId attributeFlags : UInt32) (p : Parameters)
    (attributes : List (UInt32 × Value)) (rest : List Item)
    (hname : ∀ name, p.deviceName = some name → isAscii name = true ∧ name.length < 65520) :
    networkParameters (.objectStart parametersId classId classFlags attributeId attributeFlags ::
        attributeItems ((parametersAttribute, .sparse DataType.blob
          ((recordsOf p).map fun (key, record) => (key, .blob 0 ⟨record.toArray⟩))) :: attributes) ++
        .objectEnd :: rest) = .ok p := by
  unfold networkParameters
  rw [objectAttributes_block]
  have hraw : ∀ record : List UInt8, (PValue.blob 0 ⟨record.toArray⟩).rawBytes.toList = record := by
    intro record
    simp [PValue.rawBytes, LeanS7.byteArray_toList_data]
  simp only [attributeValue, List.find?_cons, beq_self_eq_true, Option.map_some, ite_true, List.map_map]
  have hmap : (fun x : UInt32 × PValue => (x.1, x.2.rawBytes.toList)) ∘
      (fun x : UInt32 × List UInt8 => (x.1, PValue.blob 0 ⟨x.2.toArray⟩)) = id := by
    funext x; simp [hraw]
  rw [hmap, List.map_id]
  exact parameters_records p hname

end Network
end LeanS7CommPlus
