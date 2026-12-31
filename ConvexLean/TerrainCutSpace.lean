import ConvexLean.TerrainSparse

/-! Exact sizes of the six arrays retained for each cut in the terrain
    directory, and the resulting retained symbolic footprint. -/
namespace ConvexLean.CutSchedule.TerrainCutSpace

open DyadicCuts RaySearch RayLayout RayPreprocess Cost
open scoped BigOperators

structure HasWidth (A : Arrays) : Prop where
  first : A.firstAcross.size = A.side
  last : A.lastAcross.size = A.side
  least : A.firstAcrossLeft.size = A.side
  greatest : A.lastAcrossRight.size = A.side
  previous : A.lastInside.size = A.side
  next : A.firstInside.size = A.side

def slots (A : Arrays) : ℕ :=
  A.firstAcross.size + A.lastAcross.size + A.firstAcrossLeft.size +
    A.lastAcrossRight.size + A.lastInside.size + A.firstInside.size

theorem HasWidth.slots {A : Arrays} (h : HasWidth A) : slots A = 6*A.side := by
  rw [TerrainCutSpace.slots,h.first,h.last,h.least,h.greatest,h.previous,h.next]
  omega

private theorem prefix_size (s : ℕ) (endpoint : ℕ → Option ℕ) :
    (Extremes.prefixTable s endpoint).out.size = s := by
  simp [Extremes.prefixTable,Extremes.bucketHeads,List.length_scanl]

private theorem suffix_size (s : ℕ) (endpoint : ℕ → Option ℕ) :
    (Extremes.suffixTable s endpoint).out.size = s := by
  simp [Extremes.suffixTable]

private theorem install_width (A : Arrays) (L R : Inside.Internal)
    (hf : A.firstAcross.size = A.side) (hg : A.lastAcross.size = A.side)
    (hr : L.latest.size = A.side) (hl : R.earliest.size = A.side) :
    HasWidth (Extremes.install (Inside.install A L R)).out :=
  ⟨hf,hg,prefix_size A.side A.f,suffix_size A.side A.g,hr,hl⟩

private theorem join_width (A : Arrays) (L R : Inside.Internal) :
    (Inside.join A L R).out.earliest.size = 2*A.side ∧
      (Inside.join A L R).out.latest.size = 2*A.side := by
  simp [Inside.join,Nat.two_mul]

inductive SizedCuts : Hierarchy.Prepared → Prop
  | singleton : SizedCuts .singleton
  | fork {A L R} : HasWidth A → SizedCuts L → SizedCuts R → SizedCuts (.fork A L R)

theorem sized_lookup {T : Hierarchy.Prepared} (hT : SizedCuts T) (height depth index : ℕ) {A : Arrays}
    (hA : (Hierarchy.lookup height T depth index).out = some A) : HasWidth A := by
  induction hT generalizing height depth index with
  | singleton => cases height <;> simp [Hierarchy.lookup] at hA
  | @fork root L R hRoot _ _ ihL ihR =>
    cases height with
    | zero => simp [Hierarchy.lookup] at hA
    | succ h =>
      by_cases hd : depth = h
      · have he : root = A := Option.some.inj (by simpa only [Hierarchy.lookup,ite_eq_left hd] using hA)
        exact he ▸ hRoot
      · by_cases hi : index < 2 ^ (h-(depth+1))
        · exact ihL h depth index (by simpa [Hierarchy.lookup,hd,hi] using hA)
        · exact ihR h depth (index-2^(h-(depth+1))) (by simpa [Hierarchy.lookup,hd,hi] using hA)

private theorem crossing_width {n H : ℕ} {T : Terrain (Fin n)}
    (dir : Directory T (padded (atSlot n) 0 H)) (rev : Directory T.reverse (padded (atMirror n (2^H)) 0 H))
    (i : CutIndex H) :
    (readCrossing dir rev i).out.firstAcross.size = (readCrossing dir rev i).out.side ∧
      (readCrossing dir rev i).out.lastAcross.size = (readCrossing dir rev i).out.side := by
  refine ⟨?_,readCrossing_lastSize dir rev i⟩
  let pair := (pickDirectories dir rev i).out
  change (crossingArrays i pair.forward pair.backward).out.firstAcross.size = side i
  exact recordTable_size _ _

theorem built_sized {H : ℕ} (read : CutIndex H → Counted Arrays)
    (hSide : ∀ i, (read i).out.side = side i)
    (hRead : ∀ i, (read i).out.firstAcross.size = (read i).out.side ∧
      (read i).out.lastAcross.size = (read i).out.side)
    (height : ℕ) (hHeight : height ≤ H) (j : Fin (2^(H-height))) :
    let r := (buildCrossing read height hHeight j).out
    r.inner.earliest.size = 2^height ∧ r.inner.latest.size = 2^height ∧ SizedCuts r.cuts := by
  induction height with
  | zero => exact ⟨rfl,rfl,.singleton⟩
  | succ h ih =>
    let i : CutIndex H := ⟨⟨h,hHeight⟩,j⟩
    let raw := (read i).out
    let L := (buildCrossing read h (by omega) (childBlock hHeight j false)).out
    let R := (buildCrossing read h (by omega) (childBlock hHeight j true)).out
    let A := (Extremes.install (Inside.install raw L.inner R.inner)).out
    have hRaw : raw.side = 2^h := hSide i
    have hA : A.side = 2^h := hRaw
    obtain ⟨_,hL,hLC⟩ := ih (by omega : h ≤ H) (childBlock hHeight j false)
    obtain ⟨hR,_,hRC⟩ := ih (by omega : h ≤ H) (childBlock hHeight j true)
    have hWidth := install_width raw L.inner R.inner (hRead i).1 (hRead i).2
      (hL.trans hRaw.symm) (hR.trans hRaw.symm)
    have he := join_width A L.inner R.inner
    rw [hA,← Nat.pow_succ'] at he
    exact ⟨he.1,he.2,.fork hWidth hLC hRC⟩

theorem prepareCrossing_sized {n : ℕ} (T : Terrain (Fin n)) (H : ℕ) :
    SizedCuts (prepareCrossing T H).out := by
  let dir := (RayPreprocess.prepare T (atSlot n) atSlot_ordered 0 H).out.directory
  let rev := (RayPreprocess.prepare T.reverse (atMirror n (2^H)) atMirror_ordered 0 H).out.directory
  exact (built_sized (readCrossing dir rev) (readCrossing_side dir rev)
    (crossing_width dir rev) H le_rfl (rootBlock H)).2.2

theorem prepareFlatCrossing_sized {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (H : ℕ) (i : CutIndex H) : HasWidth ((prepareFlatCrossing T hX H).out.arrays i) := by
  have hC := prepareCrossing_certified T hX H
  obtain ⟨A,hA,_,_⟩ := hC.lookup i.1.isLt i.2.isLt
  change HasWidth (Hierarchy.flatAt (Hierarchy.flatten H (prepareCrossing T H).out).out i)
  rw [Hierarchy.flatten_at,hA,Option.getD_some]
  exact sized_lookup (prepareCrossing_sized T H) H i.1.val i.2.val hA

theorem cut_slots_sum {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped) (H : ℕ) :
    (∑ i, slots ((prepareFlatCrossing T hX H).out.arrays i)) ≤ 6*(H*2^H) := by
  have hEq (i : CutIndex H) : slots ((prepareFlatCrossing T hX H).out.arrays i) = 6*side i := by
    rw [(prepareFlatCrossing_sized T hX H i).slots,(prepareFlatCrossing T hX H).out.side_eq i]
  simp only [hEq,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (VisibleHierarchyCosts.cutList_side_budget H)

theorem retained_slots {n : ℕ} (T : Terrain (Fin n)) (hX : T.visibilityGraph.Capped)
    (fallback : Fin n) (allowShort : Bool) :
    let p := (TerrainSparse.prepare T hX fallback).out
    (∑ i, slots (p.setup.family.arrays i)) + SparseLiveCosts.footprint n p.graph +
      p.setup.logs.size + (TerrainSparse.assemble T hX fallback allowShort).out.length ≤
      152000012*(n*(n.log2+2)) := by
  intro p
  have hn : 0 < n := (Nat.zero_le _).trans_lt fallback.isLt
  have hPad : (2 : ℕ)^(n.log2+1) ≤ 2*n := by
    rw [Nat.pow_succ,Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hn.ne')
  have hPow : (n.log2+1)*2^(n.log2+1) ≤ 2*(n*(n.log2+2)) := by
    calc
      _ ≤ (n.log2+1)*(2*n) := Nat.mul_le_mul_left _ hPad
      _ = 2*(n*(n.log2+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hCuts := cut_slots_sum T hX (n.log2+1)
  change (∑ i, slots (p.setup.family.arrays i)) ≤ 6*((n.log2+1)*2^(n.log2+1)) at hCuts
  have hG := TerrainSparse.symbolic_footprint T hX fallback allowShort
  change SparseLiveCosts.footprint n p.graph + p.setup.logs.size +
    (TerrainSparse.assemble T hX fallback allowShort).out.length ≤ _ at hG
  omega

end ConvexLean.CutSchedule.TerrainCutSpace
