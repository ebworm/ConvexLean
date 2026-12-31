import ConvexLean.PolygonTravel
import ConvexLean.PolygonShear

/-! Existence of simple minimum-length vertex paths in compact polygonal regions. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem vertexLength_nonneg (P : Input n) (s : Fin n) (path : List (Fin n)) :
    0 ≤ walkDistance P s path := by
  induction path generalizing s with
  | nil => exact le_rfl
  | cons v tail ih => exact add_nonneg (Real.sqrt_nonneg _) (ih v)

/-- Removing a closed subwalk preserves feasibility and cannot increase length. -/
theorem simple_vertexWalk_of_walk {a b : Fin n} {path : List (Fin n)} (h : VertexWalk P R a b path) :
    ∃ xs, VertexWalk P R a b xs ∧ (a :: xs).Nodup ∧ List.Sublist xs path ∧
      walkDistance P a xs ≤ walkDistance P a path := by
  let goal (k : ℕ) := ∀ {a b : Fin n} {path : List (Fin n)}, path.length = k → VertexWalk P R a b path →
    ∃ xs, VertexWalk P R a b xs ∧ (a :: xs).Nodup ∧ List.Sublist xs path ∧
      walkDistance P a xs ≤ walkDistance P a path
  have H (k : ℕ) : goal k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b path hLen hWalk
      by_cases ha : a ∈ path
      · obtain ⟨gone,rest,hEq,hGone,hPrefix,hRest⟩ := vertexWalk_prefix hWalk ha
        have hLess : rest.length < k := by
          have hPos : 0 < gone.length := List.length_pos_iff.mpr hGone
          rw [hEq,List.length_append] at hLen
          omega
        obtain ⟨xs,hNew,hNo,hSub,hShort⟩ := ih _ hLess rfl hRest
        refine ⟨xs,hNew,hNo,hSub.trans (hEq.symm ▸ List.sublist_append_right gone rest),?_⟩
        rw [hEq,walkDistance_append hPrefix]
        linarith only [hShort,vertexLength_nonneg P a gone]
      · cases hWalk with
        | nil => exact ⟨[],.nil _,by simp,List.Sublist.refl _,le_rfl⟩
        | @cons u v w tail hEdge hTail =>
          have hLess : tail.length < k := by simp only [List.length_cons] at hLen; omega
          obtain ⟨xs,hNew,hNo,hSub,hShort⟩ := ih _ hLess rfl hTail
          refine ⟨v::xs,.cons hEdge hNew,List.nodup_cons.mpr ⟨?_,hNo⟩,hSub.cons_cons v,?_⟩
          · intro hu
            exact ha ((hSub.cons_cons v).subset hu)
          · exact add_le_add le_rfl hShort
  exact H _ rfl h

theorem exists_simple_shortest_vertexWalk (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) {a b : Fin n} {ys : List (Fin n)} (hReach : VertexWalk P R a b ys) :
    ∃ xs, VertexWalk P R a b xs ∧ (a :: xs).Nodup ∧
      ∀ zs, VertexWalk P R a b zs → walkDistance P a xs ≤ walkDistance P a zs := by
  have hIn : P.pt a ∈ R := by
    simpa only [S.closed.closure_eq] using frontier_subset_closure (S.vertices a)
  have hTranslate {s t : Fin n} {path : List (Fin n)} (hWalk : VertexWalk P R s t path) :
      PointWalk R (P.pt s) (P.pt t) (path.map P.pt) := by
    induction hWalk with
    | nil => exact .nil _
    | cons he _ ih => exact .cons he ih
  have hDistance (s : Fin n) (path : List (Fin n)) :
      pointWalkDistance (P.pt s) (path.map P.pt) = walkDistance P s path := by
    induction path generalizing s with
    | nil => rfl
    | cons v tail ih => simp [walkDistance,pointWalkDistance,ih]
  obtain ⟨route,hRoute⟩ := travel_of_pointWalk (hTranslate hReach) hIn
  obtain ⟨time,f,hTravel,optimal⟩ := travel_exists_minimum hCompact hRoute
  obtain ⟨path,hPath,hLength⟩ := vertexWalk_of_minimum_travel S hLeft hTravel optimal
  obtain ⟨xs,hX,hNo,_,hLe⟩ := simple_vertexWalk_of_walk hPath
  refine ⟨xs,hX,hNo,?_⟩
  intro zs hZ
  obtain ⟨g,hG⟩ := travel_of_pointWalk (hTranslate hZ) hIn
  rw [hLength] at hLe
  exact hLe.trans ((optimal _ _ hG).trans_eq (hDistance a zs))

theorem vertexWalk_along_boundary {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p) (a b : Fin n) :
    ∃ xs, VertexWalk P R a b xs := by
  let order := C.fromRoot a
  have hPath (k : ℕ) (hk : k < n) : ∃ xs, VertexWalk P R a (order ⟨k,hk⟩) xs := by
    induction k with
    | zero =>
      rw [show order ⟨0,hk⟩ = a from C.startsAt a ⟨0,hk⟩ rfl]
      exact ⟨[],.nil _⟩
    | succ k ih =>
      let u : Fin n := ⟨k,(Nat.lt_succ_self _).trans hk⟩
      let v : Fin n := ⟨k+1,hk⟩
      have hStep : advance u = v := Fin.ext (Nat.mod_eq_of_lt hk)
      have hNextEq : B.next (order u) = order v := by
        rw [← hNext]
        exact (C.advances a u).trans (congrArg order hStep)
      obtain ⟨xs,hX⟩ := ih u.isLt
      have he : (order u,order v) ∈ S.sides := hNextEq ▸ B.outgoing (order u)
      have hSub : frontier R ⊆ R := by
        simpa only [S.closed.closure_eq] using (frontier_subset_closure : frontier R ⊆ closure R)
      have hVis : Sees R (P.pt (order u)) (P.pt (order v)) := (S.onFrontier _ he).trans hSub
      exact ⟨xs++[order v],hX.append (.cons hVis (.nil _))⟩
  obtain ⟨xs,hX⟩ := hPath (order.symm b).val (order.symm b).isLt
  exact ⟨xs,(order.apply_symm_apply b) ▸ hX⟩

/-- Uniqueness here concerns simple minimizers. Repeated vertices are allowed when comparing lengths. -/
def SimpleGeodesicsUnique (P : Input n) (R : Set Point) : Prop :=
  ∀ s t xs ys, VertexWalk P R s t xs → VertexWalk P R s t ys →
    (s :: xs).Nodup → (s :: ys).Nodup →
    (∀ zs, VertexWalk P R s t zs → walkDistance P s xs ≤ walkDistance P s zs) →
    (∀ zs, VertexWalk P R s t zs → walkDistance P s ys ≤ walkDistance P s zs) → xs = ys

noncomputable def RootPaths.ofCompactBoundary {S : PolygonSides P R} (B : S.CyclicBoundary)
    (C : BoundaryOrder n) (hNext : ∀ p, C.next p = B.next p) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (unique : SimpleGeodesicsUnique P R) (root : Fin n) : RootPaths P R root := by
  let feasible (t : Fin n) : ∃ xs, VertexWalk P R root t xs ∧ (root :: xs).Nodup ∧
      ∀ zs, VertexWalk P R root t zs → walkDistance P root xs ≤ walkDistance P root zs := by
    obtain ⟨ys,hY⟩ := vertexWalk_along_boundary B C hNext root t
    exact exists_simple_shortest_vertexWalk S hLeft hCompact hY
  let paths (t : Fin n) := (feasible t).choose
  have spec (t : Fin n) := (feasible t).choose_spec
  refine ⟨paths,fun t => (spec t).1,fun t => (spec t).2.1,fun t => (spec t).2.2,?_⟩
  intro t xs hWalk hNo hMin
  exact unique root t xs (paths t) hWalk (spec t).1 hNo (spec t).2.1 hMin (spec t).2.2

end ConvexLean.PolygonVisibility.ParentJournal
