import LeanS7CommPlus.Browse
import LeanS7CommPlus.TagTreeAssurance
import LeanS7CommPlus.MultiIO

/-!
# Browsing some data blocks gives the program's tags

`BrowseAssurance.programTags_selected` is the point of `Browse`: following the types from some
blocks' roots gives, for those blocks, exactly the tags that the whole program's type
information gives, as long as the controller answers each EXPLORE of one type with the object
it lists for the whole program.

* `exploreTypes_ok`: the types fetched are closed: they hold every root asked for and the type
  of every member of a fetched type, each once.
* `tagsBelow_agree`: with closed types that agree with the program's, a tree below them has the
  same tags. `tagsBelow_fuel`: the bound on the nesting does not matter for types that do not
  hold themselves (`Layered`), which is what makes the two depths comparable.
* `wantedBlocks_ok`: the chosen blocks are listed blocks that a name asked for, and every name
  has one.
* `tagsOf_ok`: what browsing some blocks sends and gives. `refreshCatalog_unchanged`: "nothing
  changed" is said only after the data-block list came back the same, in any order, and every
  recorded type gave the recorded time.
-/

namespace LeanS7CommPlus.BrowseAssurance

open LeanS7 LeanS7CommPlus.SessionKeyIO LeanS7CommPlus.ClientIO LeanS7CommPlus.OperationsIO LeanS7CommPlus.MultiIO

/-! ## Closed sets of types -/

/-- Every member's type is there. -/
def Closed (types : List TypeObject) : Prop :=
  ∀ type ∈ types, ∀ typeId ∈ type.memberTypeIds, ∃ other ∈ types, other.relationId = typeId

/-- The type ids a node leads to are there. -/
def NodeIn (types : List TypeObject) : Node → Prop
  | .root typeId => ∃ type ∈ types, type.relationId = typeId
  | .member element | .item element _ =>
    ∀ typeId, element.offsets.relation = some typeId → ∃ type ∈ types, type.relationId = typeId

/-- `types` holds objects of `all`: a type it has is the one `all` has. -/
def Agrees (types all : List TypeObject) : Prop :=
  ∀ typeId, (∃ type ∈ types, type.relationId = typeId) → findType types typeId = findType all typeId

theorem findType_mem {types : List TypeObject} {typeId : UInt32} {type : TypeObject}
    (h : findType types typeId = some type) : type ∈ types ∧ type.relationId = typeId := by
  unfold findType at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem mem_memberTypeIds {type : TypeObject} {typeId : UInt32} :
    typeId ∈ type.memberTypeIds ↔ ∃ element ∈ type.vartypes, element.offsets.relation = some typeId := by
  simp [TypeObject.memberTypeIds, List.mem_eraseDups, List.mem_filterMap]

theorem members_vartype {type : TypeObject} {entry : VartypeElement × String} (h : entry ∈ type.members) :
    entry.1 ∈ type.vartypes :=
  (List.of_mem_zip h).1

theorem memberType_agree {types all : List TypeObject} (hagree : Agrees types all) {node : Node}
    (hin : NodeIn types node) : memberType types node = memberType all node := by
  cases node with
  | root typeId => exact hagree typeId hin
  | member element =>
    simp only [memberType]
    split
    · rfl
    · cases hr : element.offsets.relation with
      | none => rfl
      | some typeId => exact hagree typeId (hin typeId hr)
  | item element position =>
    simp only [memberType]
    cases hr : element.offsets.relation with
    | none => rfl
    | some typeId => exact hagree typeId (hin typeId hr)

theorem memberType_mem {types : List TypeObject} {node : Node} {type : TypeObject}
    (h : memberType types node = some type) : type ∈ types := by
  cases node with
  | root typeId => exact (findType_mem h).1
  | member element =>
    simp only [memberType] at h
    split at h
    · simp at h
    · obtain ⟨typeId, -, hf⟩ := Option.bind_eq_some_iff.mp h
      exact (findType_mem hf).1
  | item element position =>
    simp only [memberType] at h
    obtain ⟨typeId, -, hf⟩ := Option.bind_eq_some_iff.mp h
    exact (findType_mem hf).1

theorem item_agree {types all : List TypeObject} (hagree : Agrees types all) (place : Place)
    {element : VartypeElement} (hin : NodeIn types (.member element)) (position : Nat) :
    place.item types element position = place.item all element position := by
  have : itemOffset types element position = itemOffset all element position := by
    unfold itemOffset
    cases hr : element.offsets.relation with
    | none => simp only [hr]
    | some typeId => simp only [hr, hagree typeId (hin typeId hr)]
  simp only [Place.item, this]

/-- With closed types that agree with the program's, the places below are the same and lead
    only to types that are there. -/
theorem children_agree {types all : List TypeObject} (hclosed : Closed types) (hagree : Agrees types all)
    {place : Place} (hin : NodeIn types place.node) :
    place.children types = place.children all ∧ ∀ child ∈ place.children types, NodeIn types child.node := by
  have hm := memberType_agree hagree hin
  unfold Place.children
  rw [← hm]
  cases ht : memberType types place.node with
  | some type =>
    refine ⟨rfl, fun child hchild => ?_⟩
    obtain ⟨⟨element, name⟩, hentry, rfl⟩ := List.mem_map.mp hchild
    intro typeId hr
    exact hclosed type (memberType_mem ht) typeId (mem_memberTypeIds.mpr ⟨element, members_vartype hentry, hr⟩)
  | none =>
    cases hn : place.node with
    | root typeId => simp
    | item element position => simp
    | member element =>
      rw [hn] at hin
      refine ⟨?_, fun child hchild => ?_⟩
      · exact List.map_congr_left fun position _ => item_agree hagree place hin position
      · obtain ⟨position, -, rfl⟩ := List.mem_map.mp hchild
        exact hin

theorem tagsBelow_agree {types all : List TypeObject} (hclosed : Closed types) (hagree : Agrees types all) :
    ∀ (fuel : Nat) (place : Place), NodeIn types place.node → tagsBelow types fuel place = tagsBelow all fuel place
  | 0, _, _ => rfl
  | fuel + 1, place, hin => by
    obtain ⟨heq, hchildren⟩ := children_agree hclosed hagree hin
    simp only [tagsBelow, ← heq]
    cases hc : place.children types with
    | nil => rfl
    | cons first rest =>
      simp only [List.flatMap]
      congr 1
      refine List.map_congr_left fun child hchild => ?_
      exact tagsBelow_agree hclosed hagree fuel child (hchildren child (by rw [hc]; exact hchild))

/-! ## The bound on the nesting -/

/-- No type holds itself: `rank` is positive for each type and falls to the types of its
    members. A type's rank can be the most types on a path from it, itself included. -/
def Layered (types : List TypeObject) (rank : UInt32 → Nat) : Prop :=
  ∀ type ∈ types, 0 < rank type.relationId ∧ ∀ typeId ∈ type.memberTypeIds, rank typeId < rank type.relationId

/-- A bound on how deep the tree below a node is. -/
def height (rank : UInt32 → Nat) : Node → Nat
  | .root typeId => 2 * rank typeId + 1
  | .member element =>
    let array := if element.offsets.extent.isArray then 1 else 0
    match element.offsets.relation with
    | some typeId => 2 * rank typeId + 1 + array
    | none => array
  | .item element _ => match element.offsets.relation with
    | some typeId => 2 * rank typeId + 1
    | none => 0

theorem height_lt {types : List TypeObject} {rank : UInt32 → Nat} (hlayered : Layered types rank) {place child : Place}
    (h : child ∈ place.children types) : height rank child.node < height rank place.node := by
  unfold Place.children at h
  cases ht : memberType types place.node with
  | some type =>
    rw [ht] at h
    obtain ⟨⟨element, name⟩, hentry, rfl⟩ := List.mem_map.mp h
    have hchild : height rank (.member element) ≤ 2 * rank type.relationId := by
      simp only [height]
      cases hr : element.offsets.relation with
      | none =>
        have := (hlayered type (memberType_mem ht)).1
        simp only
        split <;> omega
      | some typeId =>
        have := (hlayered type (memberType_mem ht)).2 typeId (mem_memberTypeIds.mpr ⟨element, members_vartype hentry, hr⟩)
        simp only
        split <;> omega
    have hplace : 2 * rank type.relationId < height rank place.node := by
      cases hn : place.node with
      | root typeId =>
        rw [hn] at ht
        have := (findType_mem ht).2
        simp only [height, this]; omega
      | member element =>
        rw [hn] at ht
        simp only [memberType] at ht
        split at ht
        · simp at ht
        · obtain ⟨typeId, hr, hf⟩ := Option.bind_eq_some_iff.mp ht
          simp only [height, hr, (findType_mem hf).2]; omega
      | item element position =>
        rw [hn] at ht
        simp only [memberType] at ht
        obtain ⟨typeId, hr, hf⟩ := Option.bind_eq_some_iff.mp ht
        simp only [height, hr, (findType_mem hf).2]; omega
    exact Nat.lt_of_le_of_lt hchild hplace
  | none =>
    rw [ht] at h
    cases hn : place.node with
    | root typeId => rw [hn] at h; simp at h
    | item element position => rw [hn] at h; simp at h
    | member element =>
      rw [hn] at h
      obtain ⟨position, hposition, rfl⟩ := List.mem_map.mp h
      have harray : element.offsets.extent.isArray = true := by
        cases he : element.offsets.extent with
        | one => rw [he] at hposition; simp [Extent.count] at hposition
        | array _ _ => rfl
        | grid _ _ => rfl
      simp only [height, Place.item, harray, if_true]
      cases element.offsets.relation <;> simp

/-- For types that do not hold themselves, a deeper bound finds nothing more. -/
theorem tagsBelow_fuel {types : List TypeObject} {rank : UInt32 → Nat} (hlayered : Layered types rank) :
    ∀ (fuel more : Nat) (place : Place), height rank place.node < fuel → height rank place.node < more →
      tagsBelow types fuel place = tagsBelow types more place
  | 0, _, _, h, _ => by omega
  | _, 0, _, _, h => by omega
  | fuel + 1, more + 1, place, hf, hm => by
    simp only [tagsBelow]
    cases hc : place.children types with
    | nil => rfl
    | cons first rest =>
      simp only [List.flatMap]
      congr 1
      refine List.map_congr_left fun child hchild => ?_
      have := height_lt hlayered (rank := rank) (place := place) (child := child) (by rw [hc]; exact hchild)
      exact tagsBelow_fuel hlayered fuel more child (by omega) (by omega)

/-- **The tags of some blocks from their own types are their tags in the whole program**: when
    `types` holds the types of `roots` and of all their members, as the program's type
    information `all` gives them, and no type holds itself. -/
theorem programTags_selected {types all : List TypeObject} {rank : UInt32 → Nat} {roots : List Root}
    (hclosed : Closed types) (hagree : Agrees types all)
    (hroots : ∀ root ∈ roots, ∃ type ∈ types, type.relationId = root.2.2)
    (hlayered : Layered all rank) (hrank : ∀ root ∈ roots, rank root.2.2 ≤ types.length)
    (hlength : types.length ≤ all.length) : programTags types roots = programTags all roots := by
  unfold programTags
  simp only [List.flatMap]
  congr 1
  refine List.map_congr_left fun root hroot => ?_
  rw [tagsBelow_agree hclosed hagree _ (Root.place root) (hroots root hroot)]
  have := hrank root hroot
  exact tagsBelow_fuel hlayered _ _ _
    (by show 2 * rank root.2.2 + 1 < 2 * types.length + 2; omega)
    (by show 2 * rank root.2.2 + 1 < 2 * all.length + 2; omega)

/-! ## Fetching the types -/

theorem exploreTypes_step {fetch : Client → UInt32 → TraceM (Client × Option TypeObject)}
    (hfetch : ∀ {client next : Client} {typeId : UInt32} {type : TypeObject} {t t' : Trace},
      fetch client typeId t = .ok (next, some type) t' → type.relationId = typeId) :
    ∀ (fuel : Nat) (pending : List UInt32) (client : Client) (found : List TypeObject)
      {next : Client} {types : List TypeObject} {t t' : Trace},
      exploreTypes fetch fuel client pending found t = .ok (next, some types) t' →
      (found.map (·.relationId)).Nodup →
      (∀ type ∈ found, ∀ typeId ∈ type.memberTypeIds, typeId ∈ pending ∨ ∃ other ∈ found, other.relationId = typeId) →
      Closed types ∧ (∀ type ∈ found, type ∈ types) ∧ (∀ typeId ∈ pending, ∃ type ∈ types, type.relationId = typeId) ∧
        (types.map (·.relationId)).Nodup
  | fuel, [], client, found, next, types, t, t', h, hnodup, hinv => by
    simp only [exploreTypes] at h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
    exact ⟨fun type ht typeId hm => (hinv type ht typeId hm).resolve_left (by simp), fun _ h => h, by simp, hnodup⟩
  | fuel, typeId :: rest, client, found, next, types, t, t', h, hnodup, hinv => by
    rw [exploreTypes.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hthere
      obtain ⟨other, hother, heq⟩ := List.any_eq_true.mp hthere
      have heq : other.relationId = typeId := by simpa using heq
      obtain ⟨h1, h2, h3, h4⟩ := exploreTypes_step hfetch fuel rest client found h hnodup fun type ht id hm => by
        rcases hinv type ht id hm with hp | hf
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact .inr ⟨other, hother, heq⟩
          · exact .inl hp
        · exact .inr hf
      refine ⟨h1, h2, fun id hid => ?_, h4⟩
      rcases List.mem_cons.mp hid with rfl | hid
      · exact ⟨other, h2 other hother, heq⟩
      · exact h3 id hid
    · rename_i hnew
      match hfuel : fuel with
      | 0 => exact absurd h failW_not_ok
      | fuel + 1 =>
        obtain ⟨⟨stepped, answer⟩, t₁, hs, h⟩ := bind_ok h
        cases answer with
        | none =>
          obtain ⟨he, -⟩ := pure_ok h
          cases he
        | some type =>
          have hid := hfetch hs
          obtain ⟨h1, h2, h3, h4⟩ := exploreTypes_step hfetch fuel _ stepped _ h
            (by
              rw [List.map_append, List.nodup_append]
              refine ⟨hnodup, by simp, fun a ha b hb => ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              subst hb
              rintro rfl
              obtain ⟨other, hother, heq⟩ := List.mem_map.mp ha
              exact hnew (List.any_eq_true.mpr ⟨other, hother, by simp [heq, hid]⟩))
            (fun held ht id hm => by
              rcases List.mem_append.mp ht with ht | ht
              · rcases hinv held ht id hm with hp | ⟨other, hother, heq⟩
                · rcases List.mem_cons.mp hp with rfl | hp
                  · exact .inr ⟨type, by simp, hid⟩
                  · exact .inl (by simp [hp])
                · exact .inr ⟨other, by simp [hother], heq⟩
              · obtain rfl : held = type := by simpa using ht
                exact .inl (by simp [hm]))
          refine ⟨h1, fun other hother => h2 other (by simp [hother]), fun id hid' => ?_, h4⟩
          rcases List.mem_cons.mp hid' with rfl | hid'
          · exact ⟨type, h2 type (by simp), hid⟩
          · exact h3 id (by simp [hid'])
termination_by fuel pending => (fuel, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · subst hfuel; exact Prod.Lex.left _ _ (by omega)

theorem exploreType_id {client next : Client} {typeId : UInt32} {type : TypeObject} {t t' : Trace}
    (h : traceOps.exploreType client typeId t = .ok (next, some type) t') : type.relationId = typeId := by
  obtain ⟨⟨stepped, items⟩, t₁, -, h⟩ := bind_ok h
  obtain ⟨he, -⟩ := pure_ok h
  injection he with _ he
  obtain ⟨list, -, hf⟩ := Option.bind_eq_some_iff.mp he
  simpa using List.find?_some hf

/-- **The fetched types are closed**: every type asked for is there, with the type of every
    member of every fetched type, each once. -/
theorem exploreTypes_ok {client next : Client} {wanted : List UInt32} {types : List TypeObject} {fuel : Nat}
    {t t' : Trace} (h : exploreTypes traceOps.exploreType fuel client wanted [] t = .ok (next, some types) t') :
    Closed types ∧ (∀ typeId ∈ wanted, ∃ type ∈ types, type.relationId = typeId) ∧
      (types.map (·.relationId)).Nodup := by
  obtain ⟨h1, -, h3, h4⟩ := exploreTypes_step exploreType_id fuel wanted client [] h (by simp) (by simp)
  exact ⟨h1, h3, h4⟩

/-! ## Choosing the blocks -/

/-- The chosen blocks are listed blocks with a number and an access area that one of the names
    names, and every name has one. -/
theorem wantedBlocks_ok {blocks chosen : List BlockEntry} {wanted : List BlockName}
    (h : wantedBlocks blocks wanted = .ok chosen) :
    chosen.Sublist blocks ∧ (∀ entry ∈ chosen, entry.2.2 ≠ 0 ∧ entry.1 ≠ 0 ∧ ∃ name ∈ wanted, name.names entry = true) ∧
      ∀ name ∈ wanted, ∃ entry ∈ chosen, name.names entry = true := by
  unfold wantedBlocks at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i hfind
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨List.filter_sublist.trans List.filter_sublist, fun entry hentry => ?_, fun name hname => ?_⟩
  · obtain ⟨hknown, hany⟩ := List.mem_filter.mp hentry
    obtain ⟨-, hvalid⟩ := List.mem_filter.mp hknown
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hvalid
    exact ⟨hvalid.1, hvalid.2, by simpa using hany⟩
  · have := List.find?_eq_none.mp hfind name hname
    simp only [Bool.not_eq_true', Bool.not_eq_false] at this
    obtain ⟨entry, hentry, hnames⟩ := List.any_eq_true.mp this
    exact ⟨entry, List.mem_filter.mpr ⟨hentry, List.any_eq_true.mpr ⟨name, hname, hnames⟩⟩, hnames⟩

/-- What browsing some blocks gives: the tags of the chosen blocks' roots, from types that hold
    those of every root and member, or from the type information of the whole program. -/
theorem tagsOf_ok {client next : Client} {wanted : List BlockName} {tags : List Tag} {t t' : Trace}
    (h : traceOps.tagsOf client wanted t = .ok (next, tags) t') :
    ∃ blocks chosen roots types, wantedBlocks blocks wanted = .ok chosen ∧ tags = programTags types roots ∧
      ((Closed types ∧ ∀ root ∈ roots, ∃ type ∈ types, type.relationId = root.2.2) ∨
        ∃ c t₁, traceOps.typeInformation c t₁ = .ok (next, types) t') := by
  unfold SessionOps.tagsOf at h
  obtain ⟨_, t₀, -, h⟩ := bind_ok h
  obtain ⟨⟨c₁, blocks⟩, t₁, -, h⟩ := bind_ok h
  obtain ⟨chosen, t₂, hchosen, h⟩ := bind_ok h
  obtain ⟨⟨c₂, roots⟩, t₃, -, h⟩ := bind_ok h
  dsimp only at h
  generalize List.find? _ chosen = missing at h
  cases missing with
  | some entry => exact absurd h failW_not_ok
  | none =>
    obtain ⟨⟨c₃, types⟩, t₄, htypes, h⟩ := bind_ok h
    obtain ⟨he, rfl⟩ := pure_ok h
    cases he
    refine ⟨blocks, chosen, roots, types, (orFailTextW_ok hchosen).1, rfl, ?_⟩
    unfold SessionOps.typesOf at htypes
    obtain ⟨⟨c₄, answer⟩, t₅, hexplore, htypes⟩ := bind_ok htypes
    cases answer with
    | some found =>
      obtain ⟨he, -⟩ := pure_ok htypes
      cases he
      obtain ⟨hclosed, hwanted, -⟩ := exploreTypes_ok hexplore
      exact .inl ⟨hclosed, fun root hroot => hwanted _ (List.mem_reverse.mpr (List.mem_map_of_mem hroot))⟩
    | none => exact .inr ⟨c₄, t₅, htypes⟩

/-! ## A program that did not change -/

theorem tryExplore_sent {client next : Client} {exploreId : UInt32} {attributes : List UInt32}
    {items : Option (List Item)} {t t' : Trace}
    (h : traceOps.tryExplore client exploreId attributes t = .ok (next, items) t') :
    SentRequests t t' [.explore exploreId attributes] ∧ SameKind client next := by
  obtain ⟨⟨stepped, payload⟩, t₁, hs, h⟩ := bind_ok h
  obtain ⟨hsent, hk⟩ := step_sent hs
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  exact ⟨sentRequests_silent hsent (by rw [← ht]), hk⟩

/-- The EXPLORE that asks for the modification time of a type. -/
def typeTimeRequest (typeId : UInt32) : Request := .explore typeId [modifiedAttribute]

theorem typeTime_sent {client next : Client} {typeId : UInt32} {time : Option ByteArray} {t t' : Trace}
    (h : traceOps.typeTime client typeId t = .ok (next, time) t') :
    SentRequests t t' [typeTimeRequest typeId] ∧ SameKind client next := by
  obtain ⟨⟨stepped, items⟩, t₁, hx, h⟩ := bind_ok h
  obtain ⟨hsent, hk⟩ := tryExplore_sent hx
  obtain ⟨he, ht⟩ := pure_ok h
  cases he
  exact ⟨sentRequests_silent hsent (by rw [← ht]), hk⟩

/-- Each recorded type gave its recorded time when it was asked for it. -/
def TimesKept (t₀ : Trace) (times : List (UInt32 × ByteArray)) : Prop :=
  ∀ entry ∈ times, ∃ client next t t', traceOps.typeTime client entry.1 t = .ok (next, some entry.2) t' ∧
    ∃ earlier, SentRequests t₀ t earlier

theorem firstChanged_none : ∀ {times : List (UInt32 × ByteArray)} {client next : Client} {t₀ t t' : Trace}
    {earlier : List Request}, SentRequests t₀ t earlier →
    firstChanged traceOps.typeTime client times t = .ok (next, none) t' →
    TimesKept t₀ times ∧ SentRequests t t' (times.map (typeTimeRequest ·.1))
  | [], client, next, t₀, t, t', earlier, _, h => by
    simp only [firstChanged] at h
    obtain ⟨-, ht⟩ := pure_ok h
    exact ⟨by simp [TimesKept], sentRequests_nil (by rw [ht])⟩
  | (typeId, seen) :: rest, client, next, t₀, t, t', earlier, hsofar, h => by
    simp only [firstChanged] at h
    obtain ⟨⟨stepped, now⟩, t₁, hs, h⟩ := bind_ok h
    dsimp only at h
    split at h
    · rename_i hsame
      subst hsame
      obtain ⟨s₁, -⟩ := typeTime_sent hs
      obtain ⟨hkept, s₂⟩ := firstChanged_none (sentRequests_append hsofar s₁) h
      refine ⟨fun entry hentry => ?_, sentRequests_append s₁ s₂⟩
      rcases List.mem_cons.mp hentry with rfl | hentry
      · exact ⟨client, stepped, t, t₁, hs, earlier, hsofar⟩
      · exact hkept entry hentry
    · obtain ⟨he, -⟩ := pure_ok h
      cases he

/-- **"Nothing changed" is said only when nothing seen changed**: the data-block list is the
    catalog's in some order, and every recorded type gave its recorded time in this call, one
    EXPLORE each after the list, and nothing else was sent. -/
theorem refreshCatalog_unchanged {client next : Client} {catalog : ProgramCatalog} {t t' : Trace}
    (h : traceOps.refreshCatalog client catalog t = .ok (next, none) t') :
    ∃ c₁ blocks t₁, traceOps.listDataBlocks client t = .ok (c₁, blocks) t₁ ∧ blocks.Perm catalog.blocks ∧
      TimesKept t catalog.times ∧
      SentRequests t t' (dataBlocksRequest :: catalog.times.map (typeTimeRequest ·.1)) := by
  unfold SessionOps.refreshCatalog at h
  obtain ⟨⟨c₁, blocks⟩, t₁, h₁, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨⟨c₂, fresh⟩, t₂, -, h⟩ := bind_ok h
    obtain ⟨he, -⟩ := pure_ok h
    cases he
  · rename_i hperm
    obtain ⟨⟨c₂, changed⟩, t₂, h₂, h⟩ := bind_ok h
    cases changed with
    | none =>
      obtain ⟨-, ht⟩ := pure_ok h
      obtain ⟨s₁, -⟩ := listDataBlocks_sent h₁
      obtain ⟨hkept, s₂⟩ := firstChanged_none s₁ h₂
      refine ⟨c₁, blocks, t₁, h₁, ?_, hkept, sentRequests_silent (sentRequests_append s₁ s₂) (by rw [← ht])⟩
      exact List.isPerm_iff.mp (by simpa using hperm)
    | some entry =>
      obtain ⟨typeId, seen, now⟩ := entry
      dsimp only at h
      obtain ⟨⟨c₃, fresh⟩, t₃, -, h⟩ := bind_ok h
      dsimp only at h
      split at h <;> (obtain ⟨he, -⟩ := pure_ok h; cases he)

end LeanS7CommPlus.BrowseAssurance
