import ConvexLean.PolygonFunnelFanAfter

/-! An active visible fan can retain its order until the next real
visibility event on its side. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem visible_fan_key_stable {u v : Fin n} (U : RootPaths P R u) (V : RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun a => (P.pt a).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi s t : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hs : s ∈ Set.Ioo lo hi) (ht : t ∈ Set.Ioo lo hi)
    (hSeenU : Sees R (P.pt u) (sideParameterPoint (P.pt e.1) (P.pt e.2) s))
    (hSeenV : Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) s))
    (hNoU : ∀ r ∈ Set.Ioo lo hi, ¬ U.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hNoV : ∀ r ∈ Set.Ioo lo hi, ¬ V.BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hBefore : visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) s) u <
      visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) s) v) :
    visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) t) u <
      visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) t) v := by
  have hE := S.distinctEndpoints e he
  by_cases hU₁ : u = e.1
  · subst u
    by_cases hV₁ : v = e.1
    · subst v
      exact (lt_irrefl _ hBefore).elim
    · by_cases hV₂ : v = e.2 <;>
        simp [visibleFanDirectionKey,sideEndpointClass,hV₁,hV₂,hE,Prod.Lex.toLex_lt_toLex] at hBefore
  by_cases hU₂ : u = e.2
  · subst u
    by_cases hV₂ : v = e.2
    · subst v
      exact (lt_irrefl _ hBefore).elim
    · by_cases hV₁ : v = e.1 <;>
        simp [visibleFanDirectionKey,sideEndpointClass,hV₁,hV₂,hE,Prod.Lex.toLex_lt_toLex]
  by_cases hV₁ : v = e.1
  · simp [visibleFanDirectionKey,sideEndpointClass,hU₁,hU₂,hV₁,hE,Prod.Lex.toLex_lt_toLex]
  by_cases hV₂ : v = e.2
  · simp [visibleFanDirectionKey,sideEndpointClass,hU₁,hU₂,hV₂,Prod.Lex.toLex_lt_toLex] at hBefore
  have hNe : u ≠ v := fun heq => hBefore.ne (congrArg (visibleFanDirectionKey P e _) heq)
  let p := P.pt e.1
  let q := P.pt e.2
  let x := sideParameterPoint p q s
  let y := sideParameterPoint p q t
  have hSOpen : x ∈ openSegment ℝ p q :=
    ⟨1-s,s,sub_pos.mpr (hs.2.trans_le hHi),hLo.trans_lt hs.1,by ring,rfl⟩
  have hTOpen : y ∈ openSegment ℝ p q :=
    ⟨1-t,t,sub_pos.mpr (ht.2.trans_le hHi),hLo.trans_lt ht.1,by ring,rfl⟩
  have hSeeU : Sees R x (P.pt u) := by rw [Sees,segment_symm]; exact hSeenU
  have hSeeV : Sees R x (P.pt v) := by rw [Sees,segment_symm]; exact hSeenV
  have hH₁ := side_visible_vertex_has_positive_height S hLeft hGP he hSOpen hSeeU hU₁ hU₂
  have hH₂ := side_visible_vertex_has_positive_height S hLeft hGP he hSOpen hSeeV hV₁ hV₂
  have hDx : q.1 ≠ p.1 := fun h => hE (hX h).symm
  have hLine₁ := segment_collinear (openSegment_subset_segment ℝ _ _ hSOpen)
  have hLine₂ := segment_collinear (openSegment_subset_segment ℝ _ _ hTOpen)
  apply (inner_fan_key_lt_iff hDx hLine₂ ⟨hU₁,hU₂⟩ ⟨hV₁,hV₂⟩ hH₁ hH₂).mpr
  apply (visible_fan_order_constant_between_events U V S hLeft hGP hX hNe he hLo hHi hs ht ⟨hU₁,hU₂⟩
    ⟨hV₁,hV₂⟩ hSeenU hSeenV hNoU hNoV).mp
  exact (inner_fan_key_lt_iff hDx hLine₁ ⟨hU₁,hU₂⟩ ⟨hV₁,hV₂⟩ hH₁ hH₂).mp hBefore

theorem visible_fan_order_stays_sorted (trees : ∀ v : Fin n, RootPaths P R v)
    (S : PolygonSides P R) (hLeft : S.LeftNeighborhood) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun a => (P.pt a).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) {lo hi s t : ℝ} (hLo : 0 ≤ lo) (hHi : hi ≤ 1)
    (hs : s ∈ Set.Ioo lo hi) (ht : t ∈ Set.Ioo lo hi) (active : List (Fin n))
    (hSeen : ∀ v ∈ active, Sees R (P.pt v) (sideParameterPoint (P.pt e.1) (P.pt e.2) s))
    (hNo : ∀ v ∈ active, ∀ r ∈ Set.Ioo lo hi,
      ¬ (trees v).BoundaryVisibilityEvent (sideParameterPoint (P.pt e.1) (P.pt e.2) r))
    (hSorted : active.Pairwise (fun u v => visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) s) u <
      visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) s) v)) :
    active.Pairwise (fun u v => visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) t) u <
      visibleFanDirectionKey P e (sideParameterPoint (P.pt e.1) (P.pt e.2) t) v) := by
  apply List.Pairwise.imp_of_mem _ hSorted
  intro u v hu hv hLt
  exact visible_fan_key_stable (trees u) (trees v) S hLeft hGP hX he hLo hHi hs ht
    (hSeen u hu) (hSeen v hv) (hNo u hu) (hNo v hv) hLt

end

end ConvexLean.PolygonVisibility.ParentJournal
