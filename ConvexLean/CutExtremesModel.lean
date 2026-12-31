import ConvexLean.CutExtremes

/-! The computed extrema supply the first-left and last-right fields
    of the global cut model. -/
namespace ConvexLean.CutSchedule.Extremes

open OrderedGraph

structure KnownArrays (G : OrderedGraph ℕ) (base : ℕ) (A : Arrays) : Prop where
  first : ∀ {x y}, x < A.side → y < A.side →
    (A.f x = some y ↔ G.firstAcross (Offset.cut base A.side) (base+x) = (base+A.side+y : ℕ))
  last : ∀ {x y}, x < A.side → y < A.side →
    (A.g y = some x ↔ G.lastAcross (Offset.cut base A.side) (base+A.side+y) = (base+x : ℕ))
  internalLeft : ∀ {x z}, x < A.side → z < A.side →
    (A.r z = some x ↔ G.lastInsideLeft (Offset.cut base A.side) (base+z) = (base+x : ℕ))
  internalRight : ∀ {y w}, y < A.side → w < A.side →
    (A.l w = some y ↔ G.firstInsideRight (Offset.cut base A.side) (base+A.side+w) = (base+A.side+y : ℕ))

theorem qualifies_left {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : KnownArrays G base A)
    {x y : ℕ} (hx : x < A.side) (hy : y < A.side) :
    base+x ∈ G.qualifyingLeft (Offset.cut base A.side) (base+A.side+y) ↔ ∃ t ≤ y, A.f x = some t := by
  simp only [G.mem_qualifyingLeft, Offset.left_mem, hx, true_and]
  constructor
  · intro h
    have hN : G.firstAcross (Offset.cut base A.side) (base+x) ≠ ⊤ := by
      intro he
      rw [he] at h
      exact WithTop.not_top_le_coe _ h
    obtain ⟨z,hZ⟩ := WithTop.ne_top_iff_exists.mp hN
    obtain ⟨t,ht,rfl⟩ := Offset.right_coord (G.firstAcross_mem hZ.symm).1
    rw [← hZ,WithTop.coe_le_coe] at h
    exact ⟨t,by omega,(hA.first hx ht).mpr hZ.symm⟩
  · rintro ⟨t,ht,hT⟩
    rw [(hA.first hx (ht.trans_lt hy)).mp hT,WithTop.coe_le_coe]
    omega

theorem qualifies_right {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : KnownArrays G base A)
    {x y : ℕ} (hx : x < A.side) (hy : y < A.side) :
    base+A.side+y ∈ G.qualifyingRight (Offset.cut base A.side) (base+x) ↔
      ∃ t < A.side, x ≤ t ∧ A.g y = some t := by
  simp only [G.mem_qualifyingRight, Offset.right_mem, hy, true_and]
  constructor
  · intro h
    have hN : G.lastAcross (Offset.cut base A.side) (base+A.side+y) ≠ ⊥ := by
      intro he
      rw [he] at h
      exact WithBot.not_coe_le_bot _ h
    obtain ⟨z,hZ⟩ := WithBot.ne_bot_iff_exists.mp hN
    obtain ⟨t,ht,rfl⟩ := Offset.left_coord (G.lastAcross_mem hZ.symm).1
    rw [← hZ,WithBot.coe_le_coe] at h
    exact ⟨t,ht,by omega,(hA.last ht hy).mpr hZ.symm⟩
  · rintro ⟨t,ht,hT,he⟩
    rw [(hA.last ht hy).mp he,WithBot.coe_le_coe]
    omega

theorem install_models {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hA : KnownArrays G base A) :
    Offset.Models G base (install A).out := by
  refine ⟨hA.first,hA.last,?_,?_,hA.internalLeft,hA.internalRight⟩
  · intro x y hx hy
    change x < A.side at hx
    change y < A.side at hy
    change (prefixTable A.side A.f).out.getD y none = some x ↔
      (G.qualifyingLeft (Offset.cut base A.side) (base+A.side+y)).min = (base+x : ℕ)
    rw [prefixTable_lookup hx hy]
    constructor
    · rintro ⟨hX,hMin⟩
      have hMem := (qualifies_left hA hx hy).mpr hX
      apply le_antisymm (Finset.min_le hMem)
      apply Finset.le_min
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Offset.left_coord (G.mem_qualifyingLeft.mp hz).1
      apply WithTop.coe_le_coe.mpr
      have hw' := hMin w hw ((qualifies_left hA hw hy).mp hz)
      omega
    · intro h
      have hm := Finset.mem_of_min h
      refine ⟨(qualifies_left hA hx hy).mp hm,?_⟩
      intro z hz hf
      have hLe := Finset.min_le ((qualifies_left hA hz hy).mpr hf)
      rw [h,WithTop.coe_le_coe] at hLe
      omega
  · intro x y hx hy
    change x < A.side at hx
    change y < A.side at hy
    change (suffixTable A.side A.g).out.getD x none = some y ↔
      (G.qualifyingRight (Offset.cut base A.side) (base+x)).max = (base+A.side+y : ℕ)
    rw [suffixTable_lookup hx hy]
    constructor
    · rintro ⟨hY,hMax⟩
      have hMem := (qualifies_right hA hx hy).mpr hY
      apply le_antisymm _ (Finset.le_max hMem)
      apply Finset.max_le
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Offset.right_coord (G.mem_qualifyingRight.mp hz).1
      apply WithBot.coe_le_coe.mpr
      have hw' := hMax w hw ((qualifies_right hA hx hw).mp hz)
      omega
    · intro h
      have hm := Finset.mem_of_max h
      refine ⟨(qualifies_right hA hx hy).mp hm,?_⟩
      intro z hz hg
      have hLe := Finset.le_max ((qualifies_right hA hx hz).mpr hg)
      rw [h,WithBot.coe_le_coe] at hLe
      omega

end ConvexLean.CutSchedule.Extremes
