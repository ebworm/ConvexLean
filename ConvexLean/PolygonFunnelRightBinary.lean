import ConvexLean.PolygonFunnelReflection

/-! Use the reflected left-arm query on the real right arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

variable {R : Set Point} {p q : Point}

/-- Reflection exchanges the two endpoints and preserves the near and far
regions of a portal split. -/
def PortalSplit.reflectedSwapped (split : PortalSplit R p q) :
    PortalSplit (reflect '' R) (reflect q) (reflect p) where
  near := reflect '' split.near
  far := reflect '' split.far
  near_closed := reflectionHomeomorph.isClosed_image.mpr split.near_closed
  far_closed := reflectionHomeomorph.isClosed_image.mpr split.far_closed
  cover := by rw [← Set.image_union,split.cover]
  shared := by
    rw [← reflect_segment,segment_symm]
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,hEq⟩⟩
      have hSame := reflect_injective hEq
      subst y
      exact ⟨x,split.shared ▸ (show x ∈ split.near ∩ split.far from ⟨hx,hy⟩),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hBoth : x ∈ split.near ∩ split.far := split.shared.symm ▸ hx
      exact ⟨⟨x,hBoth.1,rfl⟩,⟨x,hBoth.2,rfl⟩⟩

theorem PortalSplit.reflectedSwapped_far_off_portal (split : PortalSplit R p q) :
    reflect '' (split.far \ segment ℝ p q) =
      split.reflectedSwapped.far \ segment ℝ (reflect q) (reflect p) := by
  rw [← reflect_segment,segment_symm ℝ q p]
  change reflect '' (split.far \ segment ℝ p q) = reflect '' split.far \ reflect '' segment ℝ p q
  ext z
  constructor
  · rintro ⟨x,⟨hx,hOff⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,hEq⟩
    exact hOff (reflect_injective hEq ▸ hy)
  · rintro ⟨⟨x,hx,rfl⟩,hOff⟩
    exact ⟨x,⟨hx,fun h => hOff ⟨x,h,rfl⟩⟩,rfl⟩

private theorem reflect_triangle (a b c : Point) :
    reflect '' Projection.triangle a b c = Projection.triangle (reflect b) (reflect a) (reflect c) := by
  change reflectMap '' convexHull ℝ ({a,b,c} : Set Point) =
    convexHull ℝ ({reflect b,reflect a,reflect c} : Set Point)
  rw [reflectMap.image_convexHull]
  simp only [Set.image_insert_eq,Set.image_singleton]
  exact congrArg (convexHull ℝ) (Set.insert_comm _ _ _)

end

end ConvexLean.PolygonVisibility.ParentJournal

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size)
open MeetingTree (Tree)
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root : Fin n}

/-- Run the same binary query on the right arm, using the reflected
coordinate chart but the original persistent tree. -/
def rightArmRank {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (target : Fin n) (chain : Tree n) : Counted ℕ :=
  let result := leftArmRank B.reflectedSwapped target chain
  ⟨result.out,result.steps+8⟩

/-- The mirrored rank query finds the actual predecessor on the internal
right-arm branch, without rebuilding the indexed chain in reflected
coordinates. -/
theorem rightArmRank_actual_verified {F : RootPaths P R root} {p q : Fin n} (B : FunnelBoundary F p q)
    (S : PolygonSides P R) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun u => (P.pt u).1) (hLeft : S.LeftNeighborhood)
    (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ) (hFar : ∃ x ∉ R, ∀ u, x.1 < (P.pt u).1)
    (split : PortalSplit R (P.pt p) (P.pt q)) (hRoot : P.pt root ∈ split.near)
    (hConnected : IsPreconnected (split.far \ segment ℝ (P.pt p) (P.pt q)))
    (hAnchor : ∃ z ∈ split.far \ segment ℝ (P.pt p) (P.pt q), z ∈ frontier R)
    {t a v b : Fin n} (hCell : Projection.triangle (P.pt p) (P.pt q) (P.pt t) ⊆ split.far)
    (hSign : orient (P.pt p) (P.pt q) (P.pt t) < 0)
    (hTerminal : orient (P.pt B.cusp) (P.pt p) (P.pt q) ≠ 0)
    {chain : Tree n} (hBalanced : Balanced P chain)
    (hChain : chain.lines = B.cusp :: B.v :: B.right)
    {pre post : List (Fin n)} (hList : chain.lines = pre ++ a :: v :: b :: post)
    (hParent : F.paths t = F.paths v ++ [t])
    {z : Point} (hPortal : z ∈ openSegment ℝ (P.pt p) (P.pt q))
    (hCross : z ∈ openSegment ℝ (P.pt v) (P.pt t)) :
    let answer := rightArmRank B t chain
    answer.out = pre.length+1 ∧ (chain.lines.drop answer.out).head? = some v ∧
      answer.steps ≤ 80*(2*(size chain).log2+1)+48 := by
  let Q := reflectedInput P
  let f := reflectionHomeomorph
  let reflected := B.reflectedSwapped
  let portal := split.reflectedSwapped
  have hGP' : Projection.GeneralPosition Q := by
    intro i j k hij hik hjk
    change orient (reflect (P.pt i)) (reflect (P.pt j)) (reflect (P.pt k)) ≠ 0
    rw [orient_reflect]
    exact neg_ne_zero.mpr (hGP i j k hij hik hjk)
  have hX' : Function.Injective fun i => (Q.pt i).1 := hX
  have hCompact' : IsCompact (reflect '' R) := hCompact.image f.continuous
  have hExterior' : IsPreconnected (reflect '' R)ᶜ := by
    change IsPreconnected (f '' R)ᶜ
    rw [← Set.image_compl_eq f.bijective]
    exact f.isPreconnected_image.mpr hExterior
  obtain ⟨x,hx,hFarX⟩ := hFar
  have hFar' : ∃ y ∉ reflect '' R, ∀ u, y.1 < (Q.pt u).1 := by
    refine ⟨reflect x,?_,hFarX⟩
    rintro ⟨y,hy,hEq⟩
    exact hx (reflect_injective hEq ▸ hy)
  have hRoot' : Q.pt root ∈ portal.near := ⟨P.pt root,hRoot,rfl⟩
  have hConnected' : IsPreconnected (portal.far \ segment ℝ (Q.pt q) (Q.pt p)) := by
    change IsPreconnected (split.reflectedSwapped.far \ segment ℝ (reflect (P.pt q)) (reflect (P.pt p)))
    rw [← split.reflectedSwapped_far_off_portal]
    exact f.isPreconnected_image.mpr hConnected
  have hAnchor' : ∃ y ∈ portal.far \ segment ℝ (Q.pt q) (Q.pt p), y ∈ frontier (reflect '' R) := by
    obtain ⟨y,hy,hFront⟩ := hAnchor
    have hFront' : reflect y ∈ frontier (reflect '' R) := by
      change reflect y ∈ frontier (f '' R)
      rw [← f.image_frontier]
      exact ⟨y,hFront,rfl⟩
    refine ⟨reflect y,?_,hFront'⟩
    change reflect y ∈ split.reflectedSwapped.far \ segment ℝ (reflect (P.pt q)) (reflect (P.pt p))
    rw [← split.reflectedSwapped_far_off_portal]
    exact ⟨y,hy,rfl⟩
  have hCell' : Projection.triangle (Q.pt q) (Q.pt p) (Q.pt t) ⊆ portal.far := by
    change Projection.triangle (reflect (P.pt q)) (reflect (P.pt p)) (reflect (P.pt t)) ⊆ reflect '' split.far
    rw [← reflect_triangle]
    exact Set.image_mono hCell
  have hSign' : orient (Q.pt q) (Q.pt p) (Q.pt t) < 0 := by
    change orient (reflect (P.pt q)) (reflect (P.pt p)) (reflect (P.pt t)) < 0
    rw [orient_reflect,orient_swap (P.pt q),neg_neg]
    exact hSign
  have hTerminal' : orient (Q.pt reflected.cusp) (Q.pt q) (Q.pt p) ≠ 0 := by
    change orient (reflect (P.pt B.cusp)) (reflect (P.pt q)) (reflect (P.pt p)) ≠ 0
    rw [orient_reflect,orient_swap_last,neg_neg]
    exact hTerminal
  have hPortal' : reflect z ∈ openSegment ℝ (Q.pt q) (Q.pt p) := by
    change reflect z ∈ openSegment ℝ (reflect (P.pt q)) (reflect (P.pt p))
    rw [← reflect_openSegment,openSegment_symm]
    exact ⟨z,hPortal,rfl⟩
  have hCross' : reflect z ∈ openSegment ℝ (Q.pt v) (Q.pt t) := by
    change reflect z ∈ openSegment ℝ (reflect (P.pt v)) (reflect (P.pt t))
    rw [← reflect_openSegment]
    exact ⟨z,hCross,rfl⟩
  obtain ⟨hRank,hFound,hCost⟩ :=
    leftArmRank_actual_verified reflected S.reflected hGP' hX' (S.leftNeighborhood_reflected hLeft)
      hCompact' hExterior' hFar' portal hRoot' hConnected' hAnchor' hCell' hSign' hTerminal'
      hBalanced hChain hList hParent hPortal' hCross'
  exact ⟨hRank,hFound,by change (leftArmRank reflected t chain).steps+8 ≤ _; omega⟩

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
