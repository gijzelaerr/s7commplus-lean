import LeanS7CommPlus.Session

/-!
# The cycle time, the memory usage and the limits of a CPU

What s7commplus's `cpu_usage` and `cpu_limits` modules read, each object with one
GetMultiVariables:

- theCPUexecUnit (52): the cycle times, TimeSpans in nanoseconds;
- theCPUcommon (50): the load, work and retain memory in bytes, which an S7-1500 splits into
  code and data; an S7-1200 answers 0 for these;
- the card reader (51): the memory card of an S7-1500, its load memory;
- the arrays 1037 (limits) and 1081 (what is free) of object 201.

A variable the PLC refused is left out; when it refused all, its return value is the error.

Controller evidence: TIA Portal V21 captures of a CPU 1512SP F-1 PN FW V1.8.4 and a CPU 1215C
FW V4.0, and reads of a CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9.9 and a CPU 1512SP F-1 PN FW
V4.1.6. That the arrays hold the limits is known from dotnetprojects/S7CommPlusDriver.
-/

namespace LeanS7CommPlus
namespace CpuUsage

/-! ## Replies -/

/-- The integer in a value of the datatypes these variables have. -/
def integerOf : Value → Option Int
  | .scalar (.udint v) => some v.toNat
  | .scalar (.dint v) => some v.toInt
  | .scalar (.ulint v) => some v.toNat
  | .scalar (.timespan v) => some v.toInt
  | _ => none

/-- The values of `count` variables by their place in the request, from the reply of a
    GetMultiVariables (s7commplus `variables_from_reply`). -/
def valuesOf (count : Nat) (values : List (UInt32 × Value)) : Except String (List (Nat × Int)) :=
  values.mapM fun (item, value) =>
    if item = 0 ∨ count < item.toNat then .error s!"unexpected item {item.toNat}"
    else match integerOf value with
      | some n => .ok (item.toNat - 1, n)
      | none => .error s!"variable {item.toNat} is no number"

/-- The same from a reply's bytes. Without any value, a return value that is not zero is an
    error, unless the variables are `optional`. -/
def readValues (count : Nat) (optional : Bool) (payload : ByteArray) : Except String (List (Nat × Int)) := do
  match Vlq.decodeUInt64 { data := payload } with
  | .error error => .error s!"reply to a read of CPU variables: {reprStr error}"
  | .ok (returnValue, cursor) =>
    match decodeValueList (payload.size + 1) cursor with
    | .error error => .error s!"reply to a read of CPU variables: {reprStr error}"
    | .ok (values, _) =>
      if values.isEmpty ∧ returnValue ≠ 0 ∧ !optional then
        .error s!"the read failed with return value {showCode returnValue}"
      else valuesOf count values

/-- The last value sent for the variable at a place. -/
def at? (values : List (Nat × Int)) (place : Nat) : Option Int := (values.reverse.find? (·.1 == place)).map (·.2)

/-! ## Cycle time -/

def execUnitId : UInt32 := 52
/-- The monitoring, minimum, longest, shortest and current cycle time. -/
def cycleTimeVariables : List UInt32 := [2171, 2172, 2173, 2174, 2175]

/-- Cycle times in nanoseconds; `none` for one the PLC did not send. -/
structure CycleTime where
  current : Option Int
  shortest : Option Int
  longest : Option Int
  minimum : Option Int
  monitoring : Option Int
  deriving BEq, DecidableEq, Repr

def cycleTimeOf (values : List (Nat × Int)) : CycleTime :=
  { monitoring := at? values 0, minimum := at? values 1, longest := at? values 2, shortest := at? values 3
    current := at? values 4 }

def cycleTime (payload : ByteArray) : Except String CycleTime :=
  (readValues cycleTimeVariables.length false payload).map cycleTimeOf

/-! ## Memory usage -/

def cpuCommonId : UInt32 := 50
/-- Sizes and uses: load, retain and work memory, the sizes of the code and the data memory,
    and the uses of the data and the code memory. -/
def memoryVariables : List UInt32 := [2343, 2344, 2416, 2417, 2418, 2419, 4554, 4555, 4556, 4557]
def cardReaderId : UInt32 := 51
def cardVariables : List UInt32 := [2116, 2117]

/-- The size of a memory and how much of it is in use, in bytes. -/
structure MemoryArea where
  total : Int
  used : Int
  deriving BEq, DecidableEq, Repr

structure MemoryUsage where
  load : Option MemoryArea
  work : Option MemoryArea
  code : Option MemoryArea
  data : Option MemoryArea
  retain : Option MemoryArea
  deriving BEq, DecidableEq, Repr

/-- The memory whose size and use are at these places; an S7-1200 answers 0 for the size of a
    memory it does not have. -/
def area (values : List (Nat × Int)) (size used : Nat) : Option MemoryArea :=
  match at? values size, at? values used with
  | some total, some used => if total = 0 then none else some { total, used }
  | _, _ => none

/-- The memories in the values of `memoryVariables` and `cardVariables`: the card is the load
    memory of a CPU that has one and splits its work memory. -/
def memoryUsageOf (values card : List (Nat × Int)) : MemoryUsage :=
  let code := area values 6 9
  let load := match area card 0 1, code with
    | some card, some _ => some card
    | _, _ => area values 0 1
  { load, work := area values 4 5, code, data := area values 7 8, retain := area values 2 3 }

def memoryUsage (values card : ByteArray) : Except String MemoryUsage := do
  let values ← readValues memoryVariables.length false values
  let card ← readValues cardVariables.length true card
  .ok (memoryUsageOf values card)

/-! ## Limits -/

def limitsArray : UInt32 := 1037
def freeArray : UInt32 := 1081
/-- The array and element of each limit, in the order of the fields of `Limits`. -/
def limitVariables : List (UInt32 × UInt32) :=
  [(limitsArray, 1000), (limitsArray, 1001), (limitsArray, 0), (freeArray, 0), (limitsArray, 1), (freeArray, 1),
   (limitsArray, 2), (freeArray, 2)]

def limitsRequest (form : QualifierForm) : ReadRequest :=
  { addresses := limitVariables.map fun (array, element) =>
      { symbolCrc := 0, accessArea := 201, accessSubArea := array, lids := [element] }
    form, keyQualifier := 0 }

/-- What a CPU lets its clients ask for; `none` for a limit it did not send. -/
structure Limits where
  tagsPerRead : Option Int
  tagsPerWrite : Option Int
  subscriptions : Option Int
  subscriptionsFree : Option Int
  subscribedTags : Option Int
  subscribedTagsFree : Option Int
  subscriptionMemory : Option Int
  subscriptionMemoryFree : Option Int
  deriving BEq, DecidableEq, Repr

def limitsOf (values : List (Nat × Int)) : Limits :=
  { tagsPerRead := at? values 0, tagsPerWrite := at? values 1, subscriptions := at? values 2
    subscriptionsFree := at? values 3, subscribedTags := at? values 4, subscribedTagsFree := at? values 5
    subscriptionMemory := at? values 6, subscriptionMemoryFree := at? values 7 }

def limits (payload : ByteArray) : Except String Limits :=
  (readValues limitVariables.length false payload).map limitsOf

/-! ## Theorems -/

/-- Every value reported is one the PLC sent for a variable that was asked for. -/
theorem valuesOf_sound {count : Nat} {values : List (UInt32 × Value)} {found : List (Nat × Int)}
    (h : valuesOf count values = .ok found) :
    ∀ place n, at? found place = some n →
      place < count ∧ ∃ value, (UInt32.ofNat (place + 1), value) ∈ values ∧ integerOf value = some n := by
  suffices hall : ∀ r ∈ found, r.1 < count ∧
      ∃ value, (UInt32.ofNat (r.1 + 1), value) ∈ values ∧ integerOf value = some r.2 by
    intro place n hat
    obtain ⟨r, hfind, hr⟩ := Option.map_eq_some_iff.mp hat
    have hm := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    have hp : r.1 = place := by simpa using List.find?_some hfind
    subst hp hr
    exact hall r hm
  unfold valuesOf at h
  induction values generalizing found with
  | nil => simp [pure, Except.pure] at h; subst h; simp
  | cons v rest ih =>
    obtain ⟨item, value⟩ := v
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i first hfirst
      split at h
      · cases h
      · rename_i others hothers
        cases h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · split at hfirst
          · cases hfirst
          · rename_i hitem
            simp only [not_or, Nat.not_lt] at hitem
            have hpos : item.toNat ≠ 0 := fun h0 => hitem.1 (UInt32.toNat_inj.mp h0)
            split at hfirst
            · rename_i n hn
              cases hfirst
              refine ⟨by omega, value, ?_, hn⟩
              rw [show item.toNat - 1 + 1 = item.toNat by omega, UInt32.ofNat_toNat]
              simp
            · cases hfirst
        · obtain ⟨hlt, value', hm, hn⟩ := ih hothers r hr
          exact ⟨hlt, value', List.mem_cons_of_mem _ hm, hn⟩

/-- A CPU without separate code memory has the load memory it reports itself. -/
theorem memoryUsageOf_load (values card : List (Nat × Int)) (h : area values 6 9 = none) :
    (memoryUsageOf values card).load = area values 0 1 := by
  unfold memoryUsageOf
  rw [h]
  cases area card 0 1 <;> rfl

end CpuUsage
end LeanS7CommPlus
