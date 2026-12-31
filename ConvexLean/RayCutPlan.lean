import ConvexLean.RayCut
import ConvexLean.RayTangents
import ConvexLean.RayPreprocess

/-! Use tangent contacts to prepare first-visible-neighbor searches. -/

namespace ConvexLean.RaySearch

open Cost (Counted)

variable {V : Type*} [LinearOrder V]

def Contact (T : Terrain V) (p : V) (S : Finset V) : Option V → Prop
  | none => ∀ z ∈ S, ¬ p < z
  | some m => EarliestSlopeMaximum T p S m

private theorem Contact.add_earlier {T : Terrain V} {p z : V} {S : Finset V} {c : Option V}
    (hc : Contact T p S c) (hz : z ≤ p) : Contact T p (insert z S) c := by
  classical
  cases c with
  | none =>
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hz.not_gt
    · exact hc w hw
  | some r =>
    have hMem (w : V) (hw : w ∈ insert z S) (hpw : p < w) : w ∈ S := by
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact (hpw.not_ge hz).elim
      · exact h
    exact ⟨Finset.mem_insert_of_mem hc.mem, hc.after, fun w hw hpw => hc.max w (hMem w hw hpw) hpw,
      fun w hw hpw he => hc.earliest w (hMem w hw hpw) hpw he⟩

private theorem contacts_spec (T : Terrain V) {xs : List V} {cs : List (V × Option V)}
    (hC : RayTangents.Correct T xs cs) (hS : xs.Pairwise (· < ·)) :
    cs.map Prod.fst = xs ∧ ∀ p c, (p, c) ∈ cs → p ∈ xs ∧ Contact T p xs.toFinset c := by
  classical
  induction xs generalizing cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons a as => exact False.elim hC
  | cons z xs ih =>
    cases cs with
    | nil => exact False.elim hC
    | cons a as =>
      obtain ⟨p, c⟩ := a
      obtain ⟨rfl, hHead, hRest⟩ := hC
      obtain ⟨hMap, hTail⟩ := ih hRest hS.of_cons
      refine ⟨by simp [hMap], ?_⟩
      intro q answer hFound
      rcases List.mem_cons.mp hFound with hSame | hMore
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hSame
        rw [List.toFinset_cons]
        have hContact : Contact T q xs.toFinset answer := by
          cases answer with
          | none => simp [Contact, hHead]
          | some v => exact hHead
        exact ⟨List.mem_cons_self, hContact.add_earlier le_rfl⟩
      · obtain ⟨hq, hAnswer⟩ := hTail q answer hMore
        rw [List.toFinset_cons]
        exact ⟨List.mem_cons_of_mem _ hq, hAnswer.add_earlier (((List.pairwise_cons.mp hS).1 q hq).le)⟩

theorem scan_contacts_spec (T : Terrain V) {xs : List V} (hS : xs.Pairwise (· < ·)) :
    let result := (RayTangents.scan T xs).out.contacts
    result.map Prod.fst = xs ∧ ∀ p c, (p, c) ∈ result → p ∈ xs ∧ Contact T p xs.toFinset c :=
  contacts_spec T (RayTangents.scan_correct T hS) hS

inductive CutChoice (V : Type*)
  | inactive
  | takeFirst (vertex : V)
  | fire (contact : V)

def planCut (inRight : V → Bool) (inside combined firstRight : Option V) : Counted (CutChoice V) :=
  ⟨match combined with
    | none => .inactive
    | some last =>
      if inRight last then
        match inside with
        | some r => .fire r
        | none => firstRight.elim .inactive .takeFirst
      else .inactive, 12⟩

def CutChoice.Valid (T : Terrain V) (cut : OrderedGraph.Cut V) (p : V) : CutChoice V → Prop
  | .inactive => T.visibilityGraph.firstAcross cut p = ⊤
  | .takeFirst v => T.visibilityGraph.firstAcross cut p = (v : WithTop V)
  | .fire r =>
    EarliestSlopeMaximum T p cut.left r ∧
      ∃ v, FirstIn cut.right (fun z => (through (T.pt p) (T.pt r)).Hits (T.pt z)) v ∧
        T.visibilityGraph.firstAcross cut p = (v : WithTop V)

theorem planCut_verified (T : Terrain V) (cut : OrderedGraph.Cut V) (p : V)
    (hCut : Cut p cut.left cut.right) (inRight : V → Bool) (hRight : ∀ v, inRight v ↔ v ∈ cut.right)
    (inside combined firstRight : Option V) (hInside : Contact T p cut.left inside)
    (hWhole : Contact T p (cut.left ∪ cut.right) combined)
    (hFirst : match firstRight with | none => cut.right = ∅ | some v => FirstIn cut.right (fun _ => True) v) :
    ((planCut inRight inside combined firstRight).out).Valid T cut p ∧
    (planCut inRight inside combined firstRight).steps = 12 := by
  refine ⟨?_, rfl⟩
  cases combined with
  | none =>
    apply firstAcross_eq_top_of_inactive
    rintro ⟨v, hv, hVis⟩
    exact hWhole v (Finset.mem_union.mpr (Or.inr hv)) hVis.1
  | some last =>
    have hActive : (∃ z ∈ cut.right, T.Visible p z) ↔ last ∈ cut.right :=
      active_iff_maximum_in_right T hCut hWhole
    by_cases hin : inRight last
    · have hHas := hActive.mpr ((hRight last).mp hin)
      simp only [planCut, hin, ite_true]
      cases inside with
      | none =>
        cases firstRight with
        | none =>
          obtain ⟨r, hr, _⟩ := hHas
          rw [hFirst] at hr
          exact (Finset.notMem_empty r hr).elim
        | some r => exact firstAcross_eq_firstReal T cut hCut hInside hFirst
      | some r =>
        have hr : LeftMaximum T p cut.left r := ⟨hInside.mem, hInside.after, hInside.max⟩
        obtain ⟨last, hLast⟩ := firstIn_exists hHas
        have hHit := (first_visible_iff_first_ray_hit T hCut hr).mp hLast
        exact ⟨hInside, last, hHit, firstAcross_eq_firstVisible T cut hLast⟩
    · simp only [planCut, hin, ite_false, CutChoice.Valid]
      exact firstAcross_eq_top_of_inactive T cut (fun h => hin ((hRight last).mpr (hActive.mp h)))

private theorem contact_by_index (T : Terrain V) {xs : List V} (hS : xs.Pairwise (· < ·))
    (i : Fin xs.length) :
    let p := xs[i.val]'i.isLt
    let contact := ((RayTangents.scan T xs).out.contacts.toArray.getD i.val (p, none)).2
    Contact T p xs.toFinset contact := by
  let entries := (RayTangents.scan T xs).out.contacts
  let p := xs[i.val]'i.isLt
  obtain ⟨hMap, hSpec⟩ := scan_contacts_spec T hS
  have hLen : entries.length = xs.length := by
    have h := congrArg List.length hMap
    simpa [entries] using h
  have hi : i.val < entries.length := by rw [hLen]; exact i.isLt
  have hMapRead : (entries[i.val]'hi).1 = p := by
    have he := congrArg (fun ys : List V => ys[i.val]?) hMap
    change (entries.map Prod.fst)[i.val]? = xs[i.val]? at he
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem i.isLt,
      Option.map_some] at he
    exact Option.some.inj he
  have hEntry := hSpec (entries[i.val]'hi).1 (entries[i.val]'hi).2
    (by simpa only [Prod.eta] using List.getElem_mem hi)
  change Contact T p xs.toFinset (entries.toArray.getD i.val (p, none)).2
  rw [← Array.getElem_eq_getD (h := by simpa using hi), List.getElem_toArray, ← hMapRead]
  exact hEntry.2

noncomputable def planLists (T : Terrain V) (left right : List V) (inRight : V → Bool) :
    Counted (List (V × CutChoice V)) :=
  let inside := RayTangents.scan T left
  let combined := RayTangents.scan T (left ++ right)
  let l := inside.out.contacts.toArray
  let c := combined.out.contacts.toArray
  let first := right.head?
  ⟨List.ofFn (fun i : Fin left.length =>
      let p := left[i.val]'i.isLt
      (p, (planCut inRight (l.getD i.val (p, none)).2 (c.getD i.val (p, none)).2 first).out)),
    inside.steps + combined.steps + 44 * left.length + 8 * right.length + 12⟩

theorem planLists_steps (T : Terrain V) (left right : List V) (inRight : V → Bool) :
    (planLists T left right inRight).steps ≤ 132 * left.length + 52 * right.length + 20 := by
  have hL := RayTangents.scan_steps_amortized T left
  have hC := RayTangents.scan_steps_amortized T (left ++ right)
  simp only [planLists, List.length_append, Nat.mul_add] at hC ⊢
  omega

theorem planLists_verified (T : Terrain V) (cut : OrderedGraph.Cut V) (left right : List V)
    (hL : left.toFinset = cut.left) (hR : right.toFinset = cut.right) (hOrd : (left ++ right).Pairwise (· < ·))
    (hCut : ∀ p ∈ cut.left, Cut p cut.left cut.right) (inRight : V → Bool)
    (hIn : ∀ v, inRight v ↔ v ∈ cut.right) :
    ((planLists T left right inRight).out.map Prod.fst = left) ∧
    ∀ p choice, (p, choice) ∈ (planLists T left right inRight).out → choice.Valid T cut p := by
  classical
  have hLeft : left.Pairwise (· < ·) := hOrd.sublist (List.sublist_append_left left right)
  have hFirst : match right.head? with
    | none => cut.right = ∅
    | some v => FirstIn cut.right (fun _ => True) v := by
    rw [← hR]
    have hRight : right.Pairwise (· < ·) := hOrd.sublist (List.sublist_append_right left right)
    cases right with
    | nil => rfl
    | cons r rs =>
      refine ⟨by simp, trivial, ?_⟩
      intro w hw _
      rcases List.mem_cons.mp (List.mem_toFinset.mp hw) with rfl | hw
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hRight).1 w hw).le
  constructor
  · simp only [planLists, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  · intro p choice hMem
    obtain ⟨i, hItem⟩ := List.mem_ofFn.mp hMem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hItem
    let vertex := left[i.val]'i.isLt
    have hi : i.val < (left ++ right).length := i.isLt.trans_le (by simp)
    have hV : (left ++ right)[i.val]'hi = vertex := by simp [vertex, List.getElem_append_left, i.isLt]
    have hInLeft : vertex ∈ cut.left := hL ▸ List.mem_toFinset.mpr (List.getElem_mem i.isLt)
    have hLeftContact := contact_by_index T hLeft i
    have hTotalContact := contact_by_index T hOrd ⟨i.val, hi⟩
    dsimp only at hLeftContact hTotalContact
    rw [hL] at hLeftContact
    rw [hV, List.toFinset_append, hL, hR] at hTotalContact
    exact (planCut_verified T cut vertex (hCut vertex hInLeft) inRight hIn _ _ _ hLeftContact hTotalContact hFirst).1

end ConvexLean.RaySearch
