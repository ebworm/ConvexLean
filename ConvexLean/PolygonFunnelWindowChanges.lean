import ConvexLean.PolygonFunnelMapWindow
import ConvexLean.VisibilityParentRunBudget

/-! The ray associated with a parent edge is intrinsic to that directed
edge. Therefore a parent run shares the whole geometric window. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

structure ParentRayWindow (n : ℕ) where
  parent : Fin n
  endpoint : Point

def parentRayWindow (P : Input n) (R : Set Point) (hR : IsCompact R) (a b : Fin n) :
    Option (ParentRayWindow n) := by
  classical
  exact if h : a ≠ b ∧ P.pt b ∈ R then
      let s := Classical.choose (visible_ray_has_maximum (P.distinct.ne h.1) hR h.2)
      if 0 < s then some ⟨a,outwardRay (P.pt a) (P.pt b) s⟩ else none
    else none

theorem parentRayWindow_frontier {hR : IsCompact R} {a b : Fin n} {row : ParentRayWindow n}
    (h : parentRayWindow P R hR a b = some row) : row.parent = a ∧ row.endpoint ∈ frontier R := by
  classical
  unfold parentRayWindow at h
  by_cases hPre : a ≠ b ∧ P.pt b ∈ R
  · rw [dite_eq_left hPre] at h
    let spec := visible_ray_has_maximum (P.distinct.ne hPre.1) hR hPre.2
    let s := Classical.choose spec
    change (if 0 < s then some ⟨a,outwardRay (P.pt a) (P.pt b) s⟩ else none) = some row at h
    by_cases hPos : 0 < s
    · rw [ite_eq_left hPos] at h
      cases Option.some.inj h
      have hs := Classical.choose_spec spec
      exact ⟨rfl,maximal_ray_finishes_on_frontier (P.distinct.ne hPre.1) hs.1 hs.2⟩
    · simp [hPos] at h
  · simp [hPre] at h

def rootedRayWindows (P : Input n) (R : Set Point) (hR : IsCompact R)
    (parents : Fin n → ParentMap n) (source v : Fin n) : Option (ParentRayWindow n) :=
  (parents source v).bind (parentRayWindow P R hR · v)

def rayWindowChangeSites (P : Input n) (R : Set Point) (hR : IsCompact R)
    (parents : Fin n → ParentMap n) (next : Fin n → Fin n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun key =>
    rootedRayWindows P R hR parents key.1 key.2 ≠ rootedRayWindows P R hR parents (next key.1) key.2)

/-- Across a complete boundary walk, the number of locations at which
an outward tree-edge window changes is at most n + 2m. -/
theorem rayWindowChangeSites_le_visibility (hR : IsCompact R) (C : BoundaryOrder n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hCross : BoundaryNoncrossing C trees)
    (hX : Function.Injective fun v => (P.pt v).1) :
    (rayWindowChangeSites P R hR (rootParents trees) C.next).card ≤ n+2*(visibleEdges P R).card := by
  classical
  let W := rayWindowChangeSites P R hR (rootParents trees) C.next
  let map (k : ↥W) : ChangeSite C.next (rootParents trees) := ⟨k.val,by
    have hChange := (Finset.mem_filter.mp k.property).2
    intro hSame
    exact hChange (congrArg (·.bind (parentRayWindow P R hR · k.val.2)) hSame)⟩
  have hInj : Function.Injective map := by
    intro a b h
    have he := congrArg (fun x : ChangeSite C.next (rootParents trees) => x.val) h
    exact Subtype.ext he
  have hCount := Fintype.card_le_of_injective map hInj
  rw [Fintype.card_coe] at hCount
  exact hCount.trans (change_count_le_visibility hX C.next (rootParents trees) (rootParents_visible trees)
    (one_departure_of_intervals C (rootParents trees) (rootParents_none_iff trees) (rootParents_intervals C trees hCross)))

end

end ConvexLean.PolygonVisibility.ParentJournal
