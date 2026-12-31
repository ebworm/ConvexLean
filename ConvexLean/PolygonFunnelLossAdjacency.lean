import ConvexLean.PolygonFunnelFanAfter
import ConvexLean.PolygonFunnelRayNeighbors

/-! Just before a loss, its two visible rays are adjacent in the
source's stored angular order. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped Topology

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem key_adjacent_of_no_between {β : Type} [LinearOrder β] (key : Fin n → β)
    {xs : List (Fin n)} (hOrder : xs.Pairwise fun u v => key u < key v)
    {u v : Fin n} (hu : u ∈ xs) (hv : v ∈ xs) (hUV : key u < key v)
    (hNone : ∀ w ∈ xs, ¬ (key u < key w ∧ key w < key v)) :
    (u,v) ∈ MeetingTree.neighbors xs := by
  obtain ⟨before,after,hSplit⟩ := List.append_of_mem hu
  have hOrder' := hOrder
  rw [hSplit] at hOrder'
  obtain ⟨_,hAfter,hCross⟩ := List.pairwise_append.mp hOrder'
  obtain ⟨hAfterU,hSorted⟩ := List.pairwise_cons.mp hAfter
  have hVAfter : v ∈ after := by
    rw [hSplit] at hv
    rcases List.mem_append.mp hv with hBefore | hRest
    · exact (hUV.not_gt (hCross v hBefore u List.mem_cons_self)).elim
    · rcases List.mem_cons.mp hRest with hEq | hTail
      · exact (hUV.ne (congrArg key hEq).symm).elim
      · exact hTail
  cases after with
  | nil => cases hVAfter
  | cons w tail =>
    rcases List.mem_cons.mp hVAfter with hEq | hTail
    · subst w
      exact MeetingTree.neighbors_mem.mpr ⟨before,tail,hSplit⟩
    · have hw : w ∈ xs := hSplit.symm ▸ List.mem_append_right _ (by simp)
      exact (hNone w hw ⟨hAfterU w List.mem_cons_self,(List.pairwise_cons.mp hSorted).1 v hTail⟩).elim

private theorem no_strict_key_between {e : Fin n × Fin n} {u v w : Fin n} {y : Point}
    (hE : e.1 ≠ e.2) (hX : (P.pt e.2).1 ≠ (P.pt e.1).1)
    (hLine : orient (P.pt e.1) (P.pt e.2) y = 0)
    (hU : u ≠ e.1 ∧ u ≠ e.2) (hV : v ≠ e.1 ∧ v ≠ e.2)
    (hUHeight : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt u))
    (hVHeight : 0 < orient (P.pt e.1) (P.pt e.2) (P.pt v))
    (hWHeight : w ≠ e.1 → w ≠ e.2 → 0 < orient (P.pt e.1) (P.pt e.2) (P.pt w))
    (hSign : w ≠ u → w ≠ v → 0 < orient y (P.pt u) (P.pt w)*orient y (P.pt v) (P.pt w)) :
    ¬ (visibleFanDirectionKey P e y u < visibleFanDirectionKey P e y w ∧
      visibleFanDirectionKey P e y w < visibleFanDirectionKey P e y v) := by
  rintro ⟨hLeft,hRight⟩
  have hWU : w ≠ u := fun he => hLeft.ne (congrArg (visibleFanDirectionKey P e y) he).symm
  have hWV : w ≠ v := fun he => hRight.ne (congrArg (visibleFanDirectionKey P e y) he)
  by_cases hW₁ : w = e.1
  · simp [visibleFanDirectionKey,sideEndpointClass,hW₁,hE,hV.1,hV.2,Prod.Lex.toLex_lt_toLex] at hRight
  by_cases hW₂ : w = e.2
  · simp [visibleFanDirectionKey,sideEndpointClass,hW₂,hU.1,hU.2,Prod.Lex.toLex_lt_toLex] at hLeft
  have hH := hWHeight hW₁ hW₂
  have hL := (inner_fan_key_lt_iff hX hLine hU ⟨hW₁,hW₂⟩ hUHeight hH).mp hLeft
  have hR := (inner_fan_key_lt_iff hX hLine ⟨hW₁,hW₂⟩ hV hH hVHeight).mp hRight
  have hNeg : orient y (P.pt v) (P.pt w) < 0 := by
    rw [orient_swap_last]
    exact neg_neg_of_pos hR
  exact (mul_neg_of_pos_of_neg hL hNeg).not_gt (hSign hWU hWV)

theorem loss_pair_adjacent_near_event (S : PolygonSides P R) (hLeft : S.LeftNeighborhood)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun a => (P.pt a).1)
    {u v : Fin n} (hNe : u ≠ v) {e : Fin n × Fin n} (he : e ∈ S.sides)
    (hU : u ≠ e.1 ∧ u ≠ e.2) (hV : v ≠ e.1 ∧ v ≠ e.2) {x : Point} {s : ℝ} (hS : 0 < s)
    (hRay : x = outwardRay (P.pt u) (P.pt v) s)
    (hAt : x ∈ openSegment ℝ (P.pt e.1) (P.pt e.2)) (hUSeen : Sees R x (P.pt u)) (hVSeen : Sees R x (P.pt v)) :
    ∀ᶠ y in 𝓝 x, y ∈ openSegment ℝ (P.pt e.1) (P.pt e.2) → orient y (P.pt u) (P.pt v) ≠ 0 →
      ∀ xs, xs.Pairwise (fun w z => visibleFanDirectionKey P e y w < visibleFanDirectionKey P e y z) →
        (∀ w ∈ xs, Sees R y (P.pt w)) → u ∈ xs → v ∈ xs →
          (u,v) ∈ MeetingTree.neighbors xs ∨ (v,u) ∈ MeetingTree.neighbors xs := by
  have hH₁ := side_visible_vertex_has_positive_height S hLeft hGP he hAt hUSeen hU.1 hU.2
  have hH₂ := side_visible_vertex_has_positive_height S hLeft hGP he hAt hVSeen hV.1 hV.2
  have hEnds := S.distinctEndpoints e he
  have hDX : (P.pt e.2).1 ≠ (P.pt e.1).1 := fun h => hEnds (hX h).symm
  filter_upwards [vertex_rays_do_not_interpose_near_hit hGP hNe hS hRay] with y hNear hy hOff xs hOrder hVisible hu hv
  have hLine := segment_collinear (openSegment_subset_segment ℝ _ _ hy)
  have hEachHeight (w : Fin n) (hw : w ∈ xs) (hW₁ : w ≠ e.1) (hW₂ : w ≠ e.2) :=
    side_visible_vertex_has_positive_height S hLeft hGP he hy (hVisible w hw) hW₁ hW₂
  rcases lt_or_gt_of_ne hOff with hNeg | hPos
  · have hReverse : 0 < orient y (P.pt v) (P.pt u) := by rw [orient_swap_last]; exact neg_pos.mpr hNeg
    apply Or.inr
    refine key_adjacent_of_no_between (visibleFanDirectionKey P e y) hOrder hv hu
      ((inner_fan_key_lt_iff hDX hLine hV hU hH₂ hH₁).mpr hReverse) ?_
    intro w hw
    exact no_strict_key_between hEnds hDX hLine hV hU hH₂ hH₁ (hEachHeight w hw)
      (fun hWV hWU => by rw [mul_comm]; exact hNear w hWU hWV)
  · apply Or.inl
    refine key_adjacent_of_no_between (visibleFanDirectionKey P e y) hOrder hu hv
      ((inner_fan_key_lt_iff hDX hLine hU hV hH₁ hH₂).mpr hPos) ?_
    intro w hw
    exact no_strict_key_between hEnds hDX hLine hU hV hH₁ hH₂ (hEachHeight w hw) (hNear w)

end

end ConvexLean.PolygonVisibility.ParentJournal
