import ConvexLean.PolygonSimpleOrientation
import ConvexLean.PolygonLoopRegionShearMap

/-! A cyclic list of distinct coordinates, with its simple-boundary
hypothesis, supplies the region and the orientation expected by the polygon
algorithms. The winding construction uses a shear internally and returns
to the original coordinates. -/

namespace ConvexLean.PolygonVisibility

open PolygonWinding

noncomputable section

variable {n : ℕ}

private def enumeratedCycle (labels : Equiv.Perm (Fin n)) (hn : 3 ≤ n) : VertexCycle n where
  labels := List.ofFn labels
  simple := List.nodup_ofFn.mpr labels.injective
  length := by simpa using hn

private theorem enumeratedCycle_length (labels : Equiv.Perm (Fin n)) (hn : 3 ≤ n) :
    (enumeratedCycle labels hn).labels.length = n := List.length_ofFn

private theorem enumeratedCycle_label (labels : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (i : Fin (enumeratedCycle labels hn).labels.length) :
    (enumeratedCycle labels hn).localLabel i = labels (Fin.cast (enumeratedCycle_length labels hn) i) := by
  simp only [VertexCycle.localLabel,enumeratedCycle,List.getElem_ofFn]
  exact congrArg labels (Fin.ext rfl)

private theorem enumeratedCycle_edge (labels : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (e : Fin n × Fin n) :
    e ∈ (enumeratedCycle labels hn).trace.edges ↔ ∃ i, e = (labels i,labels (finRotate n i)) := by
  let V := enumeratedCycle labels hn
  have hLen : V.labels.length = n := enumeratedCycle_length labels hn
  have hNext (i : Fin V.labels.length) :
      Fin.cast hLen (finRotate _ i) = finRotate n (Fin.cast hLen i) := by
    apply Fin.ext
    rw [Fin.val_cast,rotate_val,rotate_val,Fin.val_cast]
    exact congrArg (fun k => (i.val+1)%k) hLen
  change e ∈ (enumeratedCycle labels hn).trace.edges ↔ _
  rw [VertexCycle.trace,ParentJournal.Trace.mem_ofCycle_edges]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨Fin.cast hLen i,?_⟩
    change e = (V.localLabel i,V.localLabel (finRotate _ i)) at hi
    rwa [enumeratedCycle_label,enumeratedCycle_label,hNext] at hi
  · rintro ⟨j,hj⟩
    let i := Fin.cast hLen.symm j
    refine ⟨i,?_⟩
    change e = (V.localLabel i,V.localLabel (finRotate _ i))
    rw [enumeratedCycle_label,enumeratedCycle_label,hNext]
    simpa only [i,Fin.cast_cast,Fin.cast_eq_self] using hj

private theorem rotate_reversed (i : Fin n) : finRotate n (finRotate n i).rev = i.rev := by
  have hi := i.isLt
  apply Fin.ext
  rw [rotate_val,Fin.val_rev,Fin.val_rev,rotate_val]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i.val+1 = n by omega,Nat.mod_self,show n-(0+1)+1 = n by omega,Nat.mod_self,Nat.sub_self]

private theorem enumeratedCycle_reverse (hn : 3 ≤ n) :
    (enumeratedCycle (Fin.revPerm : Equiv.Perm (Fin n)) hn).trace =
      (enumeratedCycle (Equiv.refl (Fin n)) hn).trace.reversed := by
  have hEdges : (enumeratedCycle (Fin.revPerm : Equiv.Perm (Fin n)) hn).trace.edges =
      (enumeratedCycle (Equiv.refl (Fin n)) hn).trace.reversed.edges := by
    ext ⟨a,b⟩
    rw [(enumeratedCycle (Equiv.refl (Fin n)) hn).trace.mem_reversed,
      enumeratedCycle_edge,enumeratedCycle_edge]
    constructor
    · rintro ⟨i,hi⟩
      cases hi
      exact ⟨(finRotate n i).rev,Prod.ext rfl (rotate_reversed i).symm⟩
    · rintro ⟨i,hi⟩
      cases hi
      refine ⟨(finRotate n i).rev,?_⟩
      change (finRotate n i,i) = ((finRotate n i).rev.rev,(finRotate n (finRotate n i).rev).rev)
      rw [rotate_reversed,Fin.rev_rev,Fin.rev_rev]
  generalize (enumeratedCycle (Fin.revPerm : Equiv.Perm (Fin n)) hn).trace = A at hEdges ⊢
  generalize (enumeratedCycle (Equiv.refl (Fin n)) hn).trace.reversed = B at hEdges ⊢
  cases A
  cases B
  cases hEdges
  rfl

/-- The input lists the polygon in boundary order. Distinct vertices come
from `Input`; this condition excludes intersections between an open side
and any other side. Adjacent sides may meet at their common endpoint. -/
def SimpleCoordinateBoundary (P : Input n) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    Disjoint (openSegment ℝ (P.pt i) (P.pt (finRotate n i)))
      (segment ℝ (P.pt j) (P.pt (finRotate n j)))

private theorem SimpleCoordinateBoundary.isolated {P : Input n} (h : SimpleCoordinateBoundary P)
    (hn : 3 ≤ n) : (enumeratedCycle (Equiv.refl (Fin n)) hn).trace.Isolated P := by
  intro e he z hz f hf hDifferent hfz
  obtain ⟨i,rfl⟩ := (enumeratedCycle_edge _ _ _).mp he
  obtain ⟨j,rfl⟩ := (enumeratedCycle_edge _ _ _).mp hf
  exact Set.disjoint_left.mp (h i j (fun he => hDifferent (he ▸ rfl))) hz hfz

theorem SimpleCoordinateBoundary.sheared {P : Input n} (h : SimpleCoordinateBoundary P) :
    SimpleCoordinateBoundary (ConvexLean.sheared P) := by
  intro i j hNe
  apply Set.disjoint_left.mpr
  intro x hOpen hClosed
  change x ∈ openSegment ℝ (shear _ (P.pt i)) (shear _ (P.pt (finRotate n i))) at hOpen
  change x ∈ segment ℝ (shear _ (P.pt j)) (shear _ (P.pt (finRotate n j))) at hClosed
  rw [← shear_openSegment_image] at hOpen
  rw [← shear_segment_image] at hClosed
  obtain ⟨y,hy,rfl⟩ := hOpen
  obtain ⟨z,hz,hEq⟩ := hClosed
  exact Set.disjoint_left.mp (h i j hNe) hy ((shear_injective _ hEq) ▸ hz)

/-- The closed region uses nonzero winding together with the boundary. In
particular it has the same definition for clockwise and counterclockwise data. -/
def coordinatePolygonRegion (P : Input n) (hn : 3 ≤ n) : Set Point :=
  shear (-shearCoefficient P) ''
    (enumeratedCycle (Equiv.refl (Fin n)) hn).trace.filled (ConvexLean.sheared P)

/-- Relabel vertices along a boundary permutation without changing their coordinates. -/
def boundaryInput (P : Input n) (labels : Equiv.Perm (Fin n)) : Input n :=
  ⟨P.pt ∘ labels,P.distinct.comp labels.injective⟩

@[simp] theorem boundaryInput_pt (P : Input n) (labels : Equiv.Perm (Fin n)) (i : Fin n) :
    (boundaryInput P labels).pt i = P.pt (labels i) := rfl

theorem boundaryInput_generalPosition {P : Input n} (hGP : Projection.GeneralPosition P)
    (labels : Equiv.Perm (Fin n)) : Projection.GeneralPosition (boundaryInput P labels) :=
  fun a b c hab hac hbc => hGP (labels a) (labels b) (labels c)
    (fun he => hab (labels.injective he)) (fun he => hac (labels.injective he)) (fun he => hbc (labels.injective he))

private theorem Trace.reversed_filled_eq {P : Input n} (K : Trace n)
    (hX : Function.Injective fun i => (P.pt i).1) : K.reversed.filled P = K.filled P := by
  ext x
  change (x ∈ K.reversed.support P ∨ K.reversed.winding P x ≠ 0) ↔
    (x ∈ K.support P ∨ K.winding P x ≠ 0)
  rw [K.reversed_support,K.reversed_winding hX,neg_ne_zero]

private def loopRegionForEnumeration {P : Input n} (labels : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition (ConvexLean.sheared P))
    (hIso : (enumeratedCycle labels hn).trace.Isolated (ConvexLean.sheared P))
    (hOri : (enumeratedCycle labels hn).trace.Oriented (ConvexLean.sheared P)) :
    LoopRegion (boundaryInput P labels)
      (shear (-shearCoefficient P) '' (enumeratedCycle labels hn).trace.filled (ConvexLean.sheared P)) := by
  let V := enumeratedCycle labels hn
  have hLength : V.labels.length = n := enumeratedCycle_length labels hn
  let norm := V.loopRegion (ConvexLean.sheared P) hGP (sheared_x_injective P) hIso hOri
  let restored : LoopRegion (V.toLoop.localInput P) _ := norm.mapShear (-shearCoefficient P) (by
    intro i
    rw [V.local_pt,V.local_pt]
    exact (shear_leftInverse (shearCoefficient P) (P.pt (V.localLabel i))).symm)
  exact restored.transport hLength fun i =>
    (V.local_pt P i).trans (congrArg P.pt (enumeratedCycle_label labels hn i))

/-- Every noncrossing input boundary yields a region certificate in one of
its two boundary directions. The region and vertex coordinates are on the
original input plane. No injectivity assumption on original abscissae is needed. -/
theorem simpleCoordinateBoundary_loopRegion {P : Input n} (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    ∃ labels : Equiv.Perm (Fin n), (labels = Equiv.refl (Fin n) ∨ labels = Fin.revPerm) ∧
      Nonempty (LoopRegion (boundaryInput P labels) (coordinatePolygonRegion P hn)) := by
  let V := enumeratedCycle (Equiv.refl (Fin n)) hn
  have hNormGP := (generalPosition_sheared_iff P).mpr hGP
  have hIso : V.trace.Isolated (ConvexLean.sheared P) := hSimple.sheared.isolated hn
  rcases V.orient_either hNormGP (sheared_x_injective P) hIso with hOri | hOri
  · exact ⟨Equiv.refl _,Or.inl rfl,⟨loopRegionForEnumeration _ hn hNormGP hIso hOri⟩⟩
  · have hTrace := enumeratedCycle_reverse hn
    have hRevIso : (enumeratedCycle (Fin.revPerm : Equiv.Perm (Fin n)) hn).trace.Isolated (ConvexLean.sheared P) := by
      rw [hTrace]
      exact V.trace.open_edges_isolated_reversed hIso
    let model := loopRegionForEnumeration Fin.revPerm hn hNormGP hRevIso (hTrace ▸ hOri)
    refine ⟨Fin.revPerm,Or.inr rfl,⟨?_⟩⟩
    have hRegion : shear (-shearCoefficient P) '' (enumeratedCycle (Fin.revPerm : Equiv.Perm (Fin n)) hn).trace.filled
        (ConvexLean.sheared P) = coordinatePolygonRegion P hn := by
      rw [hTrace,Trace.reversed_filled_eq _ (sheared_x_injective P)]
      rfl
    exact hRegion ▸ model

theorem coordinatePolygonRegion_frontier {P : Input n} (hn : 3 ≤ n)
    (hGP : Projection.GeneralPosition P) (hSimple : SimpleCoordinateBoundary P) :
    frontier (coordinatePolygonRegion P hn) =
      {x | ∃ i, x ∈ segment ℝ (P.pt i) (P.pt (finRotate n i))} := by
  let V := enumeratedCycle (Equiv.refl (Fin n)) hn
  let k := shearCoefficient P
  have hX := sheared_x_injective P
  have hIso : V.trace.Isolated (ConvexLean.sheared P) := hSimple.sheared.isolated hn
  have hFront : frontier (V.trace.filled (ConvexLean.sheared P)) = V.trace.support (ConvexLean.sheared P) := by
    rcases V.orient_either ((generalPosition_sheared_iff P).mpr hGP) hX hIso with hOri | hOri
    · exact V.trace.frontier_filled_eq_support hX hIso hOri
    · rw [← Trace.reversed_filled_eq V.trace hX,← V.trace.reversed_support]
      exact V.trace.reversed.frontier_filled_eq_support hX (V.trace.open_edges_isolated_reversed hIso) hOri
  change frontier (shear (-k) '' V.trace.filled (ConvexLean.sheared P)) = _
  have hMap : shear (-k) '' frontier (V.trace.filled (ConvexLean.sheared P)) =
      frontier (shear (-k) '' V.trace.filled (ConvexLean.sheared P)) :=
    (shearHomeomorph (-k)).image_frontier _
  rw [← hMap,hFront]
  ext x
  change (∃ w ∈ V.trace.support (ConvexLean.sheared P), shear (-k) w = x) ↔ _
  constructor
  · rintro ⟨w,⟨e,he,hSeg⟩,rfl⟩
    obtain ⟨i,rfl⟩ := (enumeratedCycle_edge _ _ _).mp he
    refine ⟨i,?_⟩
    have hImage := Set.mem_image_of_mem (shear (-k)) hSeg
    rw [shear_segment_image] at hImage
    change shear (-k) w ∈ segment ℝ (shear (-k) (shear k (P.pt i)))
      (shear (-k) (shear k (P.pt (finRotate n i)))) at hImage
    rwa [shear_leftInverse k (P.pt i),shear_leftInverse k (P.pt (finRotate n i))] at hImage
  · rintro ⟨i,hi⟩
    refine ⟨shear k x,⟨(i,finRotate n i),(enumeratedCycle_edge _ _ _).mpr ⟨i,rfl⟩,?_⟩,shear_leftInverse k x⟩
    change shear k x ∈ segment ℝ (shear k (P.pt i)) (shear k (P.pt (finRotate n i)))
    rw [← shear_segment_image]
    exact Set.mem_image_of_mem _ hi

end
end ConvexLean.PolygonVisibility
