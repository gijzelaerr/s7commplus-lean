import LeanS7CommPlus.Plcsim
import LeanS7CommPlus.SessionInfo

/-!
# The legacy SystemOMS echo

A controller reports its SystemOMS version in element 315 of the ServerSessionVersion. A CPU
1214C on FW V4.7 reports 897 and then refuses the SessionKey legitimation answer to a
password, asking for the exchange that is otherwise used over TLS. When the session setup
echoes the SystemOMS an older engineering tool sends, 704, it accepts that answer
(gijzelaerr/s7commplus-python#353). Its reporter measured one CPU 1214C: FW V4.2 to V4.6 report 512 to
768 (V4.4 reports 704 itself) and accept that answer, and the CPU accepts it for an echo up to 831 and
refuses it from 832 on. This project has not tried it on a controller.

`legacySystemOmsEcho` is s7commplus's `_downgrade_system_oms_in_session_version`; the client
uses it only when it has a password (`sessionKeyEcho`). `integration/fuzz.py` compares the two
(kind `legacyoms`).
-/

namespace LeanS7CommPlus

open LeanS7

/-- The SystemOMS an older engineering tool echoes (s7commplus `LEGACY_SYSTEM_OMS`). -/
def legacySystemOms : UInt32 := 704

/-- The ServerSessionVersion with a SystemOMS above `legacySystemOms` lowered to it. Only the
    first element 315 is looked at, and only a scalar UDInt is rewritten; every other byte is kept. -/
def legacySystemOmsEcho (raw : ByteArray) : ByteArray :=
  match (Plcsim.structElements raw).find? (fun element => element.1 == sessionVersionSystemOms) with
  | none => raw
  | some (_, start, stop) =>
    if raw.get! (start - 1) ≠ DataType.udint then raw else
    match Vlq.decodeUInt32 { data := raw, offset := start } with
    | .error _ => raw
    | .ok (value, _) =>
      if value ≤ legacySystemOms then raw
      else raw.extract 0 start ++ Vlq.encodeUInt32 legacySystemOms ++ raw.extract stop raw.size

/-! ## Properties -/

/-- The echo is the controller's value, or that value with the bytes of its first element 315,
    a UDInt above the legacy value, replaced by the legacy value. -/
theorem legacySystemOmsEcho_spec (raw : ByteArray) :
    legacySystemOmsEcho raw = raw ∨
      ∃ start stop value cursor, (sessionVersionSystemOms, start, stop) ∈ Plcsim.structElements raw ∧
        Vlq.decodeUInt32 { data := raw, offset := start } = .ok (value, cursor) ∧ legacySystemOms < value ∧
        legacySystemOmsEcho raw =
          raw.extract 0 start ++ Vlq.encodeUInt32 legacySystemOms ++ raw.extract stop raw.size := by
  unfold legacySystemOmsEcho
  split
  · exact .inl rfl
  · rename_i key start stop hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hkey := List.find?_some hfind
    simp only [beq_iff_eq] at hkey
    subst hkey
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · rename_i value cursor hdecode
        split
        · exact .inl rfl
        · rename_i hle
          exact .inr ⟨start, stop, value, cursor, hmem, hdecode, UInt32.not_le.mp hle, rfl⟩

/-- A value without a SystemOMS element the walk can reach is echoed unchanged. -/
theorem legacySystemOmsEcho_absent {raw : ByteArray}
    (h : ∀ element ∈ Plcsim.structElements raw, element.1 ≠ sessionVersionSystemOms) :
    legacySystemOmsEcho raw = raw := by
  have hnone : (Plcsim.structElements raw).find? (fun element => element.1 == sessionVersionSystemOms) = none := by
    simpa [List.find?_eq_none] using h
  simp [legacySystemOmsEcho, hnone]

/-- On a struct that starts with its SystemOMS, whatever follows it, the echo holds the smaller
    of that value and the legacy one, and nothing else changes. -/
theorem legacySystemOmsEcho_udint (structId system : UInt32) (rest : ByteArray) :
    legacySystemOmsEcho (structHeader structId ++ (udintElement sessionVersionSystemOms system ++ rest)) =
      structHeader structId ++
        (udintElement sessionVersionSystemOms (if system ≤ legacySystemOms then system else legacySystemOms) ++ rest) := by
  have hheader : (structHeader structId).size = 6 := by simp [structHeader, bytes_size, ByteArray.size_append]
  let pre := structHeader structId ++ (Vlq.encodeUInt32 sessionVersionSystemOms ++ bytes #[0x00, DataType.udint])
  have hraw : ∀ value, structHeader structId ++ (udintElement sessionVersionSystemOms value ++ rest) =
      pre ++ (Vlq.encodeUInt32 value ++ rest) := by
    intro value
    have hb : bytes #[0x00, DataType.udint] = bytes #[0x00] ++ bytes #[DataType.udint] := by decide
    simp [pre, udintElement, hb, ByteArray.append_assoc]
  have hkey : Vlq.encodeUInt32 sessionVersionSystemOms = bytes #[0x82, 0x3b] := by decide +kernel
  have hpre : pre.size = 10 := by simp [pre, hheader, hkey, bytes_size, ByteArray.size_append]
  have hpos := (Vlq.encodeUInt32_size system).1
  have hsize : (pre ++ (Vlq.encodeUInt32 system ++ rest)).size = 10 + (Vlq.encodeUInt32 system).size + rest.size := by
    simp [ByteArray.size_append, hpre]; omega
  have hget : ∀ i (_ : i < 10), (pre ++ (Vlq.encodeUInt32 system ++ rest)).get! i = pre.get! i := by
    intro i hi
    simp only [ByteArray.get!, ByteArray.data_append]
    rw [getElem!_def, getElem!_def, Array.getElem?_append_left (by simpa [hpre] using hi)]
  have h1 : pre.get! 1 = 0x17 := by
    simp [pre, hkey, structHeader, bytes, ByteArray.get!, ByteArray.data_append]
  have h8 : pre.get! 8 = 0x00 := by
    simp [pre, hkey, structHeader, bytes, ByteArray.get!, ByteArray.data_append]
  have h9 : pre.get! 9 = DataType.udint := by
    simp [pre, hkey, structHeader, bytes, ByteArray.get!, ByteArray.data_append]
  have hdecKey : Vlq.decodeUInt32 { data := pre ++ (Vlq.encodeUInt32 system ++ rest), offset := 6 } =
      .ok (sessionVersionSystemOms, { data := pre ++ (Vlq.encodeUInt32 system ++ rest), offset := 8 }) := by
    have h := Vlq.decodeUInt32_encodeUInt32 sessionVersionSystemOms (structHeader structId)
      (bytes #[0x00, DataType.udint] ++ (Vlq.encodeUInt32 system ++ rest))
    have e : structHeader structId ++ (Vlq.encodeUInt32 sessionVersionSystemOms ++
        (bytes #[0x00, DataType.udint] ++ (Vlq.encodeUInt32 system ++ rest))) =
        pre ++ (Vlq.encodeUInt32 system ++ rest) := by simp [pre, ByteArray.append_assoc]
    rw [e, hheader, show (Vlq.encodeUInt32 sessionVersionSystemOms).size = 2 by rw [hkey]; rfl] at h
    exact h
  have hdec := Vlq.decodeUInt32_encodeUInt32 system pre rest
  rw [hpre] at hdec
  obtain ⟨more, hwalk⟩ : ∃ more, Plcsim.structElements (pre ++ (Vlq.encodeUInt32 system ++ rest)) =
      (sessionVersionSystemOms, 10, 10 + (Vlq.encodeUInt32 system).size) :: more := by
    unfold Plcsim.structElements
    rw [hget 1 (by omega), h1, hsize]
    obtain ⟨fuel, hfuel⟩ : ∃ fuel, 10 + (Vlq.encodeUInt32 system).size + rest.size = fuel + 1 :=
      ⟨9 + (Vlq.encodeUInt32 system).size + rest.size, by omega⟩
    rw [ite_eq_right (by simp; omega), hfuel]
    unfold Plcsim.structElements.go
    rw [ite_eq_right (by omega), hdecKey]
    simp only [show sessionVersionSystemOms ≠ 0 by decide, ↓reduceIte]
    rw [ite_eq_right (by omega), hget 8 (by omega), hget 9 (by omega), h8, h9, ite_eq_left (by decide), hdec]
    exact ⟨_, rfl⟩
  rw [hraw, hraw]
  unfold legacySystemOmsEcho
  rw [hwalk]
  simp only [List.find?_cons, beq_self_eq_true]
  rw [ite_eq_right (by rw [hget 9 (by omega), h9]; simp), hdec]
  by_cases hle : system ≤ legacySystemOms
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    have e1 : (pre ++ (Vlq.encodeUInt32 system ++ rest)).extract 0 10 = pre := by
      rw [← hpre]; simp [ByteArray.extract_append]
    have e2 : (pre ++ (Vlq.encodeUInt32 system ++ rest)).extract (10 + (Vlq.encodeUInt32 system).size)
        (pre ++ (Vlq.encodeUInt32 system ++ rest)).size = rest := by
      rw [← ByteArray.append_assoc, show 10 + (Vlq.encodeUInt32 system).size = (pre ++ Vlq.encodeUInt32 system).size by
        simp [ByteArray.size_append, hpre]]
      exact ByteArray.extract_append_eq_right rfl (by simp [ByteArray.size_append])
    rw [e1, e2, ByteArray.append_assoc]

end LeanS7CommPlus
