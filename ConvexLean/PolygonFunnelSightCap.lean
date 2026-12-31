import ConvexLean.PolygonFunnelOppositeCap

/-! Use a convex cap for a longer arm and its terminal segment for a
one-edge arm. This gives uniform coverage of the arms during sight tests. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open scoped List
open PolygonWinding

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

def FunnelBoundary.leftSightCap {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : Set Point :=
  if 3 ≤ B.leftArm.length then (B.leftCap B.leftArm_length_ge_two).filled P
  else segment ℝ (P.pt B.cusp) (P.pt p)

theorem FunnelBoundary.leftSightCap_subset_filled {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) :
    B.leftSightCap ⊆ (B.leftCap B.leftArm_length_ge_two).filled P := by
  unfold FunnelBoundary.leftSightCap
  split
  · rfl
  · intro w hw
    exact Or.inl ⟨(B.cusp,p),B.leftCap_has_closing _,hw⟩

theorem FunnelBoundary.leftSightCap_has_terminal {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : segment ℝ (P.pt B.cusp) (P.pt p) ⊆ B.leftSightCap := by
  unfold FunnelBoundary.leftSightCap
  split
  · intro w hw
    exact Or.inl ⟨(B.cusp,p),B.leftCap_has_closing _,hw⟩
  · rfl

theorem FunnelBoundary.leftCap_has_reverse_arm_edge {F : RootPaths P R root} {p q a b : Fin n}
    (B : FunnelBoundary F p q) (hPair : [a,b] <:+: B.leftArm) :
    (b,a) ∈ (B.leftCap B.leftArm_length_ge_two).edges := by
  have hReverse : [b,a] <:+: B.leftArm.reverse := reverse_pair_infix
    (xs := B.leftArm.reverse) (by simpa only [List.reverse_reverse] using hPair)
  exact Trace.ofCycle_edge_of_infix _ _ hReverse

theorem FunnelBoundary.leftSightCap_has_arm_edge {F : RootPaths P R root} {p q a b : Fin n}
    (B : FunnelBoundary F p q) (hPair : [a,b] <:+: B.leftArm) :
    segment ℝ (P.pt a) (P.pt b) ⊆ B.leftSightCap := by
  unfold FunnelBoundary.leftSightCap
  split
  · intro w hw
    exact Or.inl ⟨(b,a),B.leftCap_has_reverse_arm_edge hPair,by rwa [segment_symm]⟩
  · rename_i hShort
    have hNil : B.left = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [FunnelBoundary.leftArm,List.length_cons] at hShort
      omega
    have hWhole : B.leftArm = [B.cusp,B.u] := by simp [FunnelBoundary.leftArm,hNil]
    have hTip : B.u = p := by simpa [hWhole] using B.leftArm_tip
    rw [hWhole,hTip] at hPair
    obtain ⟨pre,post,hEq⟩ := hPair
    have hLen := congrArg List.length hEq
    have hPre : pre = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_append,List.length_cons,List.length_nil] at hLen
      omega
    have hPost : post = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_append,List.length_cons,List.length_nil] at hLen
      omega
    subst pre
    subst post
    obtain ⟨hA,hB⟩ := (show a = B.cusp ∧ b = p from by simpa using hEq)
    rw [hA,hB]

theorem FunnelBoundary.leftSightCap_convex {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    {value : ℤ} (hWinding : ∀ e ∈ B.trace.edges, B.trace.LeftEdgeWinding P e value)
    (hNonzero : value ≠ 0) (hTriangle : 0 < orient (P.pt B.cusp) (P.pt p) (P.pt q)) :
    Convex ℝ B.leftSightCap := by
  unfold FunnelBoundary.leftSightCap
  split
  · rename_i h
    exact (B.leftCap_filled_geometry S hGP hX hLeft hCompact hExterior hFar hWinding hNonzero hTriangle h).1
  · exact convex_segment _ _

def FunnelBoundary.rightSightCap {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : Set Point :=
  reflect '' B.reflectedSwapped.leftSightCap

private theorem reflect_iff_image {x : Point} {cap : Set Point} : x ∈ reflect '' cap ↔ reflect x ∈ cap := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [reflect] using hy
  · intro h
    exact ⟨reflect x,h,by simp [reflect]⟩

theorem FunnelBoundary.rightSightCap_has_terminal {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) : segment ℝ (P.pt B.cusp) (P.pt q) ⊆ B.rightSightCap := by
  intro w hw
  apply reflect_iff_image.mpr
  exact B.reflectedSwapped.leftSightCap_has_terminal
    (show reflect w ∈ segment ℝ (reflect (P.pt B.cusp)) (reflect (P.pt q)) by
      rw [← reflect_segment]
      exact ⟨w,hw,rfl⟩)

theorem FunnelBoundary.rightSightCap_has_arm_edge {F : RootPaths P R root} {p q a b : Fin n}
    (B : FunnelBoundary F p q) (hPair : [b,a] <:+: B.rightArm) :
    segment ℝ (P.pt a) (P.pt b) ⊆ B.rightSightCap := by
  intro w hw
  apply reflect_iff_image.mpr
  exact B.reflectedSwapped.leftSightCap_has_arm_edge hPair
    (show reflect w ∈ segment ℝ (reflect (P.pt b)) (reflect (P.pt a)) by
      rw [← reflect_segment,segment_symm]
      exact ⟨w,hw,rfl⟩)

theorem FunnelBoundary.sightCaps_cover_trace_arms {F : RootPaths P R root} {p q : Fin n}
    (B : FunnelBoundary F p q) {e : Fin n × Fin n} (he : e ∈ B.trace.edges) (hne : e ≠ (p,q)) :
    segment ℝ (P.pt e.1) (P.pt e.2) ⊆ B.leftSightCap ∨
      segment ℝ (P.pt e.1) (P.pt e.2) ⊆ B.rightSightCap := by
  rcases B.trace_edge_on_arm_or_portal (show (e.1,e.2) ∈ B.trace.edges from he) with hl | hp | hr
  · exact Or.inl (B.leftSightCap_has_arm_edge hl)
  · exact (hne hp).elim
  · exact Or.inr (B.rightSightCap_has_arm_edge hr)

end

end ConvexLean.PolygonVisibility.ParentJournal
