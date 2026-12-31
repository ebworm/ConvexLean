import ConvexLean.VisibilityDeltaGeodesic

/-! A family of unique shortest paths supplies the parent rows used by the journal. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open PathRepresentation (Walk)

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem walkDistance_nonneg (P : Input n) (a : Fin n) (xs : List (Fin n)) :
    0 ≤ walkDistance P a xs := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons v tail ih => exact add_nonneg (Real.sqrt_nonneg _) (ih v)

private theorem vertexWalk_end_mem {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs) :
    b ∈ a :: xs := by
  induction h with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- A convex region gives a shortest-path row of direct paths. -/
def RootPaths.ofConvex (hR : Convex ℝ R) (hIn : ∀ v, P.pt v ∈ R)
    (hGP : Projection.GeneralPosition P) (root : Fin n) : RootPaths P R root := by
  let path (v : Fin n) := if v = root then [] else [v]
  have hSee (v : Fin n) : Sees R (P.pt root) (P.pt v) := hR.segment_subset (hIn root) (hIn v)
  refine ⟨path,?_,?_,?_,?_⟩
  · intro v
    by_cases h : v = root
    · subst v
      simpa [path] using (show VertexWalk P R root root [] from .nil _)
    · simpa [path,h] using (show VertexWalk P R root v [v] from .cons (hSee v) (.nil _))
  · intro v
    by_cases h : v = root
    · simp [path,h]
    · simp [path,h,Ne.symm h]
  · intro v xs hWalk
    by_cases h : v = root
    · simpa [path,h,walkDistance] using walkDistance_nonneg P root xs
    · simpa [path,h,walkDistance] using VertexWalk.distance_le hWalk
  · intro v xs hWalk hSimple hMin
    by_cases h : v = root
    · subst v
      cases xs with
      | nil => simp [path]
      | cons u rest =>
        cases hWalk with
        | cons _ hTail => exact ((List.nodup_cons.mp hSimple).1 (vertexWalk_end_mem hTail)).elim
    · have he := (visible_iff_shortest_hop (Ne.symm h) hGP hWalk hSimple hMin).mp (hSee v)
      simpa [path,h] using he

theorem RootPaths.root_path_nil {root : Fin n} (F : RootPaths P R root) : F.paths root = [] :=
  (F.unique root [] (.nil _) (by simp) (fun ys _ => walkDistance_nonneg P root ys)).symm

def rootParents (trees : ∀ r : Fin n, RootPaths P R r) (s : Fin n) : ParentMap n :=
  fun v => ((trees v).paths s).head?

theorem rootParents_none_iff (trees : ∀ r : Fin n, RootPaths P R r) (s v : Fin n) :
    rootParents trees s v = none ↔ s = v := by
  constructor
  · intro h
    have he : (trees v).paths s = [] := List.head?_eq_none_iff.mp h
    have hw := (trees v).feasible s
    rw [he] at hw
    cases hw
    rfl
  · rintro rfl
    simp [rootParents, (trees s).root_path_nil]

theorem rootParents_visible (trees : ∀ r : Fin n, RootPaths P R r) {s v u : Fin n}
    (h : rootParents trees s v = some u) : v ≠ u ∧ Sees R (P.pt v) (P.pt u) := by
  obtain ⟨tail, he⟩ := List.head?_eq_some_iff.mp h
  have hw := (trees v).feasible s
  have hn := (trees v).nodup s
  rw [he] at hw hn
  have hNe : v ≠ u := fun hu => (List.nodup_cons.mp hn).1 (hu ▸ List.mem_cons_self)
  cases hw with
  | cons hSee _ => exact ⟨hNe, hSee⟩

private theorem walk_head_eq_end {a b : Fin n} {xs : List (Fin n)} (h : VertexWalk P R a b xs)
    (hn : xs.Nodup) (he : xs.head? = some b) : xs = [b] := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp he
  cases h with
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ hTail =>
      exact ((List.nodup_cons.mp hn).1 (vertexWalk_end_mem hTail)).elim

theorem rootParents_oneHop (trees : ∀ r : Fin n, RootPaths P R r) (hGP : Projection.GeneralPosition P)
    {s v : Fin n} (hne : s ≠ v) : rootParents trees s v = some s ↔ Sees R (P.pt s) (P.pt v) := by
  have hPath := (trees v).feasible s
  have hNodup := (trees v).nodup s
  have hDirect := visible_iff_shortest_hop hne.symm hGP hPath hNodup ((trees v).shortest s)
  constructor
  · intro h
    have he := walk_head_eq_end hPath (List.nodup_cons.mp hNodup).2 h
    rw [Sees, segment_symm]
    exact hDirect.mpr he
  · intro h
    have hRev : Sees R (P.pt v) (P.pt s) := by rw [Sees, segment_symm]; exact h
    simp [rootParents, hDirect.mp hRev]

theorem rootParents_reversed (trees : ∀ r : Fin n, RootPaths P R r) (s v : Fin n) :
    rootParents trees s v = ((s :: (trees s).paths v).dropLast).getLast? := by
  have hRev := vertexWalk_reverse ((trees s).feasible v)
  have hMin := minimum_walk_reverse ((trees s).feasible v) ((trees s).shortest v)
  have hSimple := vertexWalk_reverse_nodup ((trees s).feasible v) ((trees s).nodup v)
  have hEq := (trees v).unique s _ hRev hSimple hMin
  rw [parent_is_reversed_first_hop, hEq]
  rfl

/-- Tree chords do not alternate in the boundary order starting from the root. -/
def BoundaryNoncrossing (C : BoundaryOrder n) (trees : ∀ r : Fin n, RootPaths P R r) : Prop :=
  ∀ t a b c d, (trees t).TreeEdge a b → (trees t).TreeEdge c d →
    ¬ CrossInBoundary ((C.fromRoot t).symm a).val ((C.fromRoot t).symm b).val
        ((C.fromRoot t).symm c).val ((C.fromRoot t).symm d).val

private theorem walk_rank {E : Fin n → Fin n → Prop} (rank : Fin n → ℕ)
    {a b : Fin n} {xs : List (Fin n)} (w : Walk E a b xs) :
    Walk (fun i j => ∃ u v, rank u = i ∧ rank v = j ∧ E u v)
      (rank a) (rank b) (xs.map rank) := by
  induction w with
  | nil => exact .nil _
  | @cons a b c rest hEdge _ ih => exact .cons ⟨a,b,rfl,rfl,hEdge⟩ ih

theorem rootParents_intervals (C : BoundaryOrder n) (trees : ∀ r : Fin n, RootPaths P R r)
    (noncrossing : BoundaryNoncrossing C trees) (t i j k : Fin n)
    (hi : 0 < i.val) (hij : i < j) (hjk : j < k)
    (hSame : rootParents trees (C.fromRoot t i) t = rootParents trees (C.fromRoot t k) t) :
    rootParents trees (C.fromRoot t i) t = rootParents trees (C.fromRoot t j) t := by
  let F := trees t
  let order := C.fromRoot t
  let rank := fun v => (order.symm v).val
  let branch : ℕ → Option (Fin n) := fun u =>
    if hu : u < n then (F.paths (order ⟨u,hu⟩)).head? else none
  let E : ℕ → ℕ → Prop := fun i j => ∃ u v, rank u = i ∧ rank v = j ∧ F.TreeEdge u v
  have hAt (u : Fin n) : branch (rank u) = (F.paths u).head? := by
    simp [branch,rank,(order.symm u).isLt]
  have hIndex (u : Fin n) : rank (order u) = u.val := by simp [rank]
  have hRoot : rank t = 0 := by
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt t.isLt⟩
    rw [← C.startsAt t z rfl]
    exact hIndex z
  have hPos (u : Fin n) (hNe : u ≠ t) : 0 < rank u := by
    by_contra! hz
    have hZero : (order.symm u).val = 0 := Nat.eq_zero_of_le_zero hz
    exact hNe ((order.apply_symm_apply u).symm.trans (C.startsAt t (order.symm u) hZero))
  have hNoncross (a b c d : ℕ) (ab : E a b) (cd : E c d) : ¬ CrossInBoundary a b c d := by
    obtain ⟨u,v,rfl,rfl,huv⟩ := ab
    obtain ⟨w,z,rfl,rfl,hwz⟩ := cd
    exact noncrossing t u v w z huv hwz
  let a := order i
  let b := order j
  let c := order k
  have hA : (F.paths a).head? ≠ none := by
    intro h
    have he := (rootParents_none_iff trees a t).mp h
    have hr := hIndex i
    change rank a = i.val at hr
    rw [he,hRoot] at hr
    omega
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hA
  have hA' : (F.paths a).head? = some p := hp
  have hC : (F.paths c).head? = some p := hSame.symm.trans hA'
  obtain ⟨xs,hw,htags⟩ := F.branch_connected hA' hC
  have hWithin : ∃ us, Walk E (rank a) (rank c) us ∧
      ∀ u ∈ rank a :: us, 0 < u ∧ branch u = branch (rank a) := by
    refine ⟨xs.map rank,walk_rank rank hw,?_⟩
    intro u hu
    change u ∈ (a :: xs).map rank at hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have hTag := htags v hv
    have hNe : v ≠ t := by
      rintro rfl
      simp [F.root_path_nil] at hTag
    exact ⟨hPos v hNe, (hAt v).trans (hTag.trans (hA'.symm.trans (hAt a).symm))⟩
  have hToRoot : ∃ ys, Walk E (rank b) 0 ys ∧
      ∀ u ∈ rank b :: ys, u = 0 ∨ branch u = branch (rank b) := by
    let rev := (t :: F.paths b).reverse.tail
    refine ⟨rev.map rank,?_,?_⟩
    · rw [← hRoot]
      exact walk_rank rank (walk_reverse F.treeEdge_symm (F.walk_edges b))
    · intro u hu
      change u ∈ (b :: rev).map rank at hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inr rfl
      · have hFull : v ∈ t :: F.paths b := List.mem_reverse.mp (List.mem_of_mem_tail hv)
        rcases List.mem_cons.mp hFull with rfl | hPath
        · exact Or.inl hRoot
        · exact Or.inr ((hAt v).trans ((F.same_first_hop hPath).trans (hAt b).symm))
  have hab : rank a < rank b := by simpa only [a,b,hIndex] using (show i.val < j.val from hij)
  have hbc : rank b < rank c := by simpa only [b,c,hIndex] using (show j.val < k.val from hjk)
  have he := branch_between branch hNoncross hWithin hToRoot hab hbc
  rw [hAt,hAt] at he
  exact he

end ConvexLean.PolygonVisibility.ParentJournal
