import ConvexLean.VisibilityDeltaReports
import ConvexLean.PathRepresentation

/-! Noncrossing branches force first-hop classes to be intervals in boundary order. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

def CrossInBoundary (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (d < a ∧ a < c ∧ c < b)

private theorem crosses_point {E : ℕ → ℕ → Prop} {x z k : ℕ} {xs : List ℕ}
    (h : Walk E x z xs) (hx : x < k) (hz : k < z) (hAvoid : k ∉ x :: xs) :
    ∃ a b, a ∈ x :: xs ∧ b ∈ x :: xs ∧ a < k ∧ k < b ∧ E a b := by
  induction h with
  | nil => omega
  | @cons u v w tail huv hTail ih =>
    have hV : v ≠ k := fun he => hAvoid (List.mem_cons_of_mem u (he ▸ List.mem_cons_self))
    rcases lt_or_gt_of_ne hV with hlt | hgt
    · obtain ⟨a,b,ha,hb,hak,hkb,hEdge⟩ := ih hlt hz (fun hh => hAvoid (List.mem_cons_of_mem u hh))
      exact ⟨a,b,List.mem_cons_of_mem u ha,List.mem_cons_of_mem u hb,hak,hkb,hEdge⟩
    · exact ⟨u,v,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,hx,hgt,huv⟩

private theorem exits_interval {E : ℕ → ℕ → Prop} {x z a b : ℕ} {xs : List ℕ}
    (h : Walk E x z xs) (hx : a < x ∧ x < b) (hz : z < a) (hA : a ∉ x :: xs) (hB : b ∉ x :: xs) :
    ∃ c d, E c d ∧ CrossInBoundary a b c d := by
  induction h with
  | nil => omega
  | @cons u v w tail huv hTail ih =>
    by_cases hI : a < v ∧ v < b
    · exact ih hI hz (fun hh => hA (List.mem_cons_of_mem u hh)) (fun hh => hB (List.mem_cons_of_mem u hh))
    · have hva : v ≠ a := fun he => hA (List.mem_cons_of_mem u (he ▸ List.mem_cons_self))
      have hvb : v ≠ b := fun he => hB (List.mem_cons_of_mem u (he ▸ List.mem_cons_self))
      have hOut : v < a ∨ b < v := by omega
      rcases hOut with hL | hR
      · exact ⟨u,v,huv,Or.inr ⟨hL,hx.1,hx.2⟩⟩
      · exact ⟨u,v,huv,Or.inl ⟨hx.1,hx.2,hR⟩⟩

theorem branch_between {K : Type*} {E : ℕ → ℕ → Prop} (branch : ℕ → K) {x y z : ℕ}
    (hNoncross : ∀ a b c d, E a b → E c d → ¬ CrossInBoundary a b c d)
    (hWithin : ∃ xs, Walk E x z xs ∧ ∀ u ∈ x :: xs, 0 < u ∧ branch u = branch x)
    (hToRoot : ∃ ys, Walk E y 0 ys ∧ ∀ u ∈ y :: ys, u = 0 ∨ branch u = branch y)
    (hxy : x < y) (hyz : y < z) : branch x = branch y := by
  by_contra hDiff
  obtain ⟨xs,hPath,hTag⟩ := hWithin
  have hAvoid : y ∉ x :: xs := fun h => hDiff (hTag y h).2.symm
  obtain ⟨a,b,ha,hb,hay,hyb,hEdge⟩ := crosses_point hPath hxy hyz hAvoid
  obtain ⟨ys,hPathY,hYTag⟩ := hToRoot
  have hN (u : ℕ) (hu : u ∈ x :: xs) : u ∉ y :: ys := by
    intro hu'
    obtain ⟨hU,hBr⟩ := hTag u hu
    rcases hYTag u hu' with he | hBr'
    · omega
    · exact hDiff (hBr.symm.trans hBr')
  obtain ⟨c,d,hOther,hCross⟩ := exits_interval hPathY ⟨hay,hyb⟩ (hTag a ha).1 (hN a ha) (hN b hb)
  exact hNoncross a b c d hEdge hOther hCross

theorem branch_contiguous {K : Type*} {E : ℕ → ℕ → Prop} (branch : ℕ → K)
    (hNoncross : ∀ a b c d, E a b → E c d → ¬ CrossInBoundary a b c d)
    (hWithin : ∀ x z, 0 < x → x < z → branch x = branch z →
      ∃ xs, Walk E x z xs ∧ ∀ u ∈ x :: xs, 0 < u ∧ branch u = branch x)
    (hToRoot : ∀ y, 0 < y → ∃ ys, Walk E y 0 ys ∧ ∀ u ∈ y :: ys, u = 0 ∨ branch u = branch y) :
    ∀ x y z, 0 < x → x < y → y < z → branch x = branch z → branch x = branch y := by
  intro x y z hx hxy hyz hSame
  exact branch_between branch hNoncross (hWithin x z hx (hxy.trans hyz) hSame)
    (hToRoot y (hx.trans hxy)) hxy hyz

section Budget

open scoped BigOperators

variable {n : ℕ}

def advance (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

structure BoundaryOrder (n : ℕ) where
  next : Fin n → Fin n
  fromRoot : Fin n → (Fin n ≃ Fin n)
  startsAt : ∀ t i, i.val = 0 → fromRoot t i = t
  advances : ∀ t i, next (fromRoot t i) = fromRoot t (advance i)

theorem one_departure_of_intervals (C : BoundaryOrder n) (parent : Fin n → ParentMap n)
    (hNone : ∀ p t, parent p t = none ↔ p=t)
    (hInterval : ∀ (t i j k : Fin n), 0 < i.val → i < j → j < k →
      parent (C.fromRoot t i) t = parent (C.fromRoot t k) t →
        parent (C.fromRoot t i) t = parent (C.fromRoot t j) t) :
    ∀ {p q t}, parent p t = parent q t → parent p t ≠ parent (C.next p) t →
      parent q t ≠ parent (C.next q) t → p=q := by
  intro p q t he hp hq
  let i := (C.fromRoot t).symm p
  let k := (C.fromRoot t).symm q
  have hi : C.fromRoot t i = p := (C.fromRoot t).apply_symm_apply p
  have hk : C.fromRoot t k = q := (C.fromRoot t).apply_symm_apply q
  have hEnd (u v : Fin n) (hu : 0 < u.val) (huv : u < v)
      (heq : parent (C.fromRoot t u) t = parent (C.fromRoot t v) t) :
      parent (C.fromRoot t u) t = parent (C.next (C.fromRoot t u)) t := by
    have hlt : u.val < v.val := huv
    have hN : u.val+1 < n := (Nat.succ_le_of_lt hlt).trans_lt v.isLt
    let w : Fin n := ⟨u.val+1,hN⟩
    have hw : advance u = w := Fin.ext (Nat.mod_eq_of_lt hN)
    rw [C.advances,hw]
    have huw : u < w := Nat.lt_succ_self _
    rcases lt_or_eq_of_le (show w ≤ v from Nat.succ_le_of_lt hlt) with h | rfl
    · exact hInterval t u w v hu huw h heq
    · exact heq
  by_cases hi0 : i.val = 0
  · have hpt : p=t := hi.symm.trans (C.startsAt t i hi0)
    have hv := (hNone p t).mpr hpt
    exact hpt.trans ((hNone q t).mp (he.symm.trans hv)).symm
  by_cases hk0 : k.val = 0
  · have hqt : q=t := hk.symm.trans (C.startsAt t k hk0)
    have hv := (hNone q t).mpr hqt
    exact ((hNone p t).mp (he.trans hv)).trans hqt.symm
  rcases lt_trichotomy i k with h | h | h
  · apply False.elim
    apply hp
    rw [← hi]
    apply hEnd i k (Nat.pos_of_ne_zero hi0) h
    rwa [hi,hk]
  · exact hi.symm.trans ((congrArg (C.fromRoot t) h).trans hk)
  · apply False.elim
    apply hq
    rw [← hk]
    apply hEnd k i (Nat.pos_of_ne_zero hk0) h
    rw [hi,hk]
    exact he.symm

/-- A parent run is charged at the transition where the current parent ceases to apply. -/
abbrev ChangeSite (next : Fin n → Fin n) (parent : Fin n → ParentMap n) :=
  {p : Fin n × Fin n // parent p.1 p.2 ≠ parent (next p.1) p.2}

noncomputable instance (next : Fin n → Fin n) (parent : Fin n → ParentMap n) :
    Fintype (ChangeSite next parent) := by
  unfold ChangeSite
  classical
  infer_instance

abbrev RunLabel (n : ℕ) := Fin n × Option (Fin n)

def charge (next : Fin n → Fin n) (parent : Fin n → ParentMap n)
    (p : ChangeSite next parent) : RunLabel n := (p.val.2,parent p.val.1 p.val.2)

theorem change_count_le_labels (next : Fin n → Fin n) (parent : Fin n → ParentMap n)
    (A : Finset (RunLabel n))
    (hAllowed : ∀ p : ChangeSite next parent, charge next parent p ∈ A)
    (hOneRun : ∀ {p q v}, parent p v = parent q v →
      parent p v ≠ parent (next p) v → parent q v ≠ parent (next q) v → p = q) :
    Fintype.card (ChangeSite next parent) ≤ A.card := by
  let f (p : ChangeSite next parent) : A := ⟨charge next parent p,hAllowed p⟩
  have hInj : Function.Injective f := by
    rintro ⟨⟨p,u⟩,hp⟩ ⟨⟨q,v⟩,hq⟩ he
    have he' : (u,parent p u) = (v,parent q v) := congrArg Subtype.val he
    obtain ⟨rfl,hVal⟩ := Prod.mk.inj he'
    exact Subtype.ext (Prod.ext (hOneRun hVal hp hq) rfl)
  simpa using Fintype.card_le_of_injective f hInj

theorem change_count_le_visibility {P : Input n} {R : Set Point}
    (hx : Function.Injective (fun v => (P.pt v).1)) (next : Fin n → Fin n) (parent : Fin n → ParentMap n)
    (hEdges : ∀ {p v u}, parent p v = some u → v ≠ u ∧ Sees R (P.pt v) (P.pt u))
    (hOneRun : ∀ {p q v}, parent p v = parent q v →
      parent p v ≠ parent (next p) v → parent q v ≠ parent (next q) v → p = q) :
    Fintype.card (ChangeSite next parent) ≤ n+2*(visibleEdges P R).card := by
  let both (e : Edge n) : List (RunLabel n) := [(e.1,some e.2),(e.2,some e.1)]
  let labels : List (RunLabel n) := (List.finRange n).map (fun v => (v,none)) ++
    (visibleEdges P R).toList.flatMap both
  have hSize : labels.length = n+2*(visibleEdges P R).card := by
    simp [labels,List.length_flatMap,both,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [← hSize]
  refine (change_count_le_labels next parent labels.toFinset ?_ hOneRun).trans
    (List.toFinset_card_le labels)
  rintro ⟨⟨s,v⟩,_⟩
  rw [List.mem_toFinset]
  change (v,parent s v) ∈ labels
  cases h : parent s v with
  | none => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩)
  | some u =>
    obtain ⟨hNe,hSee⟩ := hEdges h
    rcases lt_or_gt_of_ne (fun he => hNe (hx he)) with hvu | huv
    · have hMem : (v,u) ∈ visibleEdges P R := by
        classical
        simp [visibleEdges,hvu,hSee]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(v,u),Finset.mem_toList.mpr hMem,by simp [both]⟩)
    · have hSee' : Sees R (P.pt u) (P.pt v) := by rw [Sees,segment_symm]; exact hSee
      have hMem : (u,v) ∈ visibleEdges P R := by
        classical
        simp [visibleEdges,huv,hSee']
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u,v),Finset.mem_toList.mpr hMem,by simp [both]⟩)

end Budget
end ConvexLean.PolygonVisibility.ParentJournal
