import ConvexLean.CutExtremesModel

/-! The bottom-up transfer of the first and last internal neighbors
    across two sibling intervals. Indices in each table are local. -/
namespace ConvexLean.CutSchedule.Inside

open Cost (Counted)
open OrderedGraph

structure Internal where
  earliest : Array (Option ℕ)
  latest : Array (Option ℕ)

def Internal.first (a : Internal) (x : ℕ) : Option ℕ := a.earliest.getD x none
def Internal.last (a : Internal) (x : ℕ) : Option ℕ := a.latest.getD x none

def singleton : Internal := ⟨#[none],#[none]⟩

def join (A : Arrays) (oldLeft oldRight : Internal) : Counted Internal :=
  let s := A.side
  let earlyLeft := Array.ofFn fun i : Fin s => oldLeft.first i.val
  let earlyRight := Array.ofFn fun i : Fin s =>
    if (A.g i.val).isSome then A.a i.val else (oldRight.first i.val).map (s + ·)
  let lateLeft := Array.ofFn fun i : Fin s =>
    if (A.f i.val).isSome then (A.b i.val).map (s + ·) else oldLeft.last i.val
  let lateRight := Array.ofFn fun i : Fin s => (oldRight.last i.val).map (s + ·)
  ⟨⟨earlyLeft ++ earlyRight,lateLeft ++ lateRight⟩,72*s+12⟩

theorem join_steps (A : Arrays) (L R : Internal) : (join A L R).steps = 72*A.side+12 := rfl

def install (A : Arrays) (L R : Internal) : Arrays :=
  { A with lastInside := L.latest, firstInside := R.earliest }

theorem install_lookups (A : Arrays) (L R : Internal) :
    (install A L R).r = L.last ∧ (install A L R).l = R.first := ⟨rfl,rfl⟩

noncomputable section
open scoped Classical

def predecessors (G : OrderedGraph ℕ) (base size x : ℕ) : Finset ℕ :=
  open Classical in (Finset.Ico base (base+size)).filter (G.edge · x)

def successors (G : OrderedGraph ℕ) (base size x : ℕ) : Finset ℕ :=
  open Classical in (Finset.Ico base (base+size)).filter (G.edge x ·)

structure Models (G : OrderedGraph ℕ) (base size : ℕ) (T : Internal) : Prop where
  first : ∀ {x z}, x < size → z < size →
    (T.first x = some z ↔ (predecessors G base size (base+x)).min = (base+z : ℕ))
  last : ∀ {x z}, x < size → z < size →
    (T.last x = some z ↔ (successors G base size (base+x)).max = (base+z : ℕ))
  first_bound : ∀ {x z}, x < size → T.first x = some z → z < size
  last_bound : ∀ {x z}, x < size → T.last x = some z → z < size

theorem singleton_models (G : OrderedGraph ℕ) (base : ℕ) : Models G base 1 singleton := by
  have hP : predecessors G base 1 base = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hZ,hE⟩ := Finset.mem_filter.mp hz
    have hLt := G.edge_lt hE
    exact hLt.not_ge (Finset.mem_Ico.mp hZ).1
  have hS : successors G base 1 base = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hZ,hE⟩ := Finset.mem_filter.mp hz
    have hLt := G.edge_lt hE
    have hu := (Finset.mem_Ico.mp hZ).2
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro x z hx hz
    obtain rfl : x = 0 := by omega
    simp [Internal.first,singleton,hP]
  · intro x z hx hz
    obtain rfl : x = 0 := by omega
    simp [Internal.last,singleton,hS]
  · intro x z hx h
    obtain rfl : x = 0 := by omega
    simp [Internal.first,singleton] at h
  · intro x z hx h
    obtain rfl : x = 0 := by omega
    simp [Internal.last,singleton] at h

structure Crossing (G : OrderedGraph ℕ) (base : ℕ) (A : Arrays) : Prop where
  first : ∀ {x y}, x < A.side → y < A.side →
    (A.f x = some y ↔ G.firstAcross (Offset.cut base A.side) (base+x) = (base+A.side+y : ℕ))
  last : ∀ {x y}, x < A.side → y < A.side →
    (A.g y = some x ↔ G.lastAcross (Offset.cut base A.side) (base+A.side+y) = (base+x : ℕ))
  first_bound : ∀ {x y}, x < A.side → A.f x = some y → y < A.side
  last_bound : ∀ {x y}, y < A.side → A.g y = some x → x < A.side

theorem install_known {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} {L R : Internal}
    (hF : Crossing G base A) (hL : Models G base A.side L) (hR : Models G (base+A.side) A.side R) :
    Extremes.KnownArrays G base (install A L R) := by
  exact ⟨hF.first,hF.last,(fun hx hz => hL.last hz hx),fun hy hw => hR.first hw hy⟩

private theorem split_predecessors (G : OrderedGraph ℕ) (base s x : ℕ) :
    predecessors G base (s+s) x = predecessors G base s x ∪ predecessors G (base+s) s x := by
  ext z
  by_cases he : G.edge z x
  · simp only [predecessors,Finset.mem_union,Finset.mem_filter,Finset.mem_Ico,he,and_true]
    omega
  · simp [predecessors,he]

private theorem split_successors (G : OrderedGraph ℕ) (base s x : ℕ) :
    successors G base (s+s) x = successors G base s x ∪ successors G (base+s) s x := by
  ext z
  by_cases he : G.edge x z
  · simp only [successors,Finset.mem_union,Finset.mem_filter,Finset.mem_Ico,he,and_true]
    omega
  · simp [successors,he]

private theorem predecessor_right_empty {G : OrderedGraph ℕ} {base s x : ℕ} (hx : x < s) :
    predecessors G (base+s) s (base+x) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hZ,hE⟩ := Finset.mem_filter.mp hz
  have hz := (Finset.mem_Ico.mp hZ).1
  have hE' := G.edge_lt hE
  omega

private theorem successor_left_empty {G : OrderedGraph ℕ} (base s y : ℕ) :
    successors G base s (base+s+y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hZ,hE⟩ := Finset.mem_filter.mp hz
  have hz := (Finset.mem_Ico.mp hZ).2
  have hE' := G.edge_lt hE
  omega

theorem no_first_across {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hM : Offset.Models G base A) {x : ℕ} (hx : x < A.side) (hf : A.f x = none) :
    G.rightNeighbors (Offset.cut base A.side) (base+x) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hR,hE⟩ := G.mem_rightNeighbors.mp hz
  obtain ⟨y,hy,rfl⟩ := Offset.right_coord hR
  obtain ⟨_,_,hf',_⟩ := Offset.first_compiles hM hx hy hE
  rw [hf] at hf'
  contradiction

theorem no_last_across {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays}
    (hM : Offset.Models G base A) {y : ℕ} (hy : y < A.side) (hg : A.g y = none) :
    G.leftNeighbors (Offset.cut base A.side) (base+A.side+y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hL,hE⟩ := G.mem_leftNeighbors.mp hz
  obtain ⟨x,hx,rfl⟩ := Offset.left_coord hL
  obtain ⟨_,_,hg',_⟩ := Offset.last_compiles hM hx hy hE
  rw [hg] at hg'
  contradiction

theorem active_last {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hM : Offset.Models G base A) (hX : G.Capped)
    {x f : ℕ} (hx : x < A.side) (hf : f < A.side) (h : A.f x = some f) :
    ∃ z < A.side, A.b x = some z ∧
      (successors G (base+A.side) A.side (base+x)).max = (base+A.side+z : ℕ) := by
  have hF := (hM.first hx hf).mp h
  obtain ⟨hR,he⟩ := G.firstAcross_mem hF
  obtain ⟨z,hZ⟩ := Finset.max_of_nonempty
    (show (G.rightNeighbors (Offset.cut base A.side) (base+x)).Nonempty from
      ⟨base+A.side+f,G.mem_rightNeighbors.mpr ⟨hR,he⟩⟩)
  obtain ⟨z',hz',rfl⟩ := Offset.right_coord (G.mem_rightNeighbors.mp (Finset.mem_of_max hZ)).1
  have hB := G.last_right_eq hX (Offset.cut base A.side) (Offset.left_mem.mpr hx) hF
  exact ⟨z',hz',(hM.lastRight hx hz').mpr (hB.symm.trans hZ),hZ⟩

theorem active_first {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} (hM : Offset.Models G base A) (hX : G.Capped)
    {y g : ℕ} (hy : y < A.side) (hg : g < A.side) (h : A.g y = some g) :
    ∃ z < A.side, A.a y = some z ∧ (predecessors G base A.side (base+A.side+y)).min = (base+z : ℕ) := by
  have hG := (hM.last hg hy).mp h
  obtain ⟨hL,he⟩ := G.lastAcross_mem hG
  obtain ⟨z,hZ⟩ := Finset.min_of_nonempty
    (show (G.leftNeighbors (Offset.cut base A.side) (base+A.side+y)).Nonempty from
      ⟨base+g,G.mem_leftNeighbors.mpr ⟨hL,he⟩⟩)
  obtain ⟨z',hz',rfl⟩ := Offset.left_coord (G.mem_leftNeighbors.mp (Finset.mem_of_min hZ)).1
  have hA := G.first_left_eq hX (Offset.cut base A.side) (Offset.right_mem.mpr hy) hG
  exact ⟨z',hz',(hM.firstLeft hz' hy).mpr (hA.symm.trans hZ),hZ⟩

private theorem ofFn_get_left {s : ℕ} {l r : Fin s → Option ℕ} {x : ℕ} (hx : x < s) :
    ((Array.ofFn l) ++ (Array.ofFn r)).getD x none = l ⟨x,hx⟩ := by
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_left (by simpa using hx),
    Array.getElem?_ofFn,dite_eq_left hx]
  rfl

private theorem ofFn_get_right {s : ℕ} {l r : Fin s → Option ℕ} {x : ℕ} (hx : x < s) :
    ((Array.ofFn l) ++ (Array.ofFn r)).getD (s+x) none = r ⟨x,hx⟩ := by
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_right (by simp),Array.size_ofFn,Nat.add_sub_cancel_left,
    Array.getElem?_ofFn,dite_eq_left hx]
  rfl

theorem first_join_left (A : Arrays) (L R : Internal) {x : ℕ} (hx : x < A.side) :
    (join A L R).out.first x = L.first x := ofFn_get_left hx

theorem first_join_right (A : Arrays) (L R : Internal) {y : ℕ} (hy : y < A.side) :
    (join A L R).out.first (A.side+y) =
      if (A.g y).isSome then A.a y else (R.first y).map (A.side + ·) := ofFn_get_right hy

theorem last_join_left (A : Arrays) (L R : Internal) {x : ℕ} (hx : x < A.side) :
    (join A L R).out.last x = if (A.f x).isSome then (A.b x).map (A.side + ·) else L.last x :=
  ofFn_get_left hx

theorem last_join_right (A : Arrays) (L R : Internal) {y : ℕ} (hy : y < A.side) :
    (join A L R).out.last (A.side+y) = (R.last y).map (A.side + ·) := ofFn_get_right hy

private theorem shifted_first {G : OrderedGraph ℕ} {base s y z : ℕ} {R : Internal}
    (hR : Models G (base+s) s R) (hy : y < s) :
    (R.first y).map (s + ·) = some z ↔
      (predecessors G (base+s) s (base+s+y)).min = (base+z : ℕ) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨w,hW,rfl⟩
    simpa only [Nat.add_assoc] using (hR.first hy (hR.first_bound hy hW)).mp hW
  · intro he
    have hMem := Finset.mem_of_min he
    have hRange := Finset.mem_Ico.mp (Finset.mem_filter.mp hMem).1
    have hw : z-s < s := by omega
    have hShift : s + (z-s) = z := by omega
    refine ⟨z-s,(hR.first hy hw).mpr ?_,hShift⟩
    simpa only [Nat.add_assoc,hShift] using he

private theorem shifted_last {G : OrderedGraph ℕ} {base s y z : ℕ} {R : Internal}
    (hR : Models G (base+s) s R) (hy : y < s) :
    (R.last y).map (s + ·) = some z ↔
      (successors G (base+s) s (base+s+y)).max = (base+z : ℕ) := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨w,hW,rfl⟩
    simpa only [Nat.add_assoc] using (hR.last hy (hR.last_bound hy hW)).mp hW
  · intro he
    have hMem := Finset.mem_of_max he
    have hRange := Finset.mem_Ico.mp (Finset.mem_filter.mp hMem).1
    have hw : z-s < s := by omega
    have hShift : s + (z-s) = z := by omega
    refine ⟨z-s,(hR.last hy hw).mpr ?_,hShift⟩
    simpa only [Nat.add_assoc,hShift] using he

private theorem first_union_active {G : OrderedGraph ℕ} {base s x w : ℕ}
    (hw : w < s) (h : (predecessors G base s x).min = (base+w : ℕ)) :
    (predecessors G base (s+s) x).min = (base+w : ℕ) := by
  rw [split_predecessors]
  apply le_antisymm
  · exact Finset.min_le (Finset.mem_union_left _ (Finset.mem_of_min h))
  · apply Finset.le_min
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · simpa only [h] using Finset.min_le hz
    · have hz' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1).1
      exact WithTop.coe_le_coe.mpr (by omega)

private theorem last_union_active {G : OrderedGraph ℕ} {base s x w : ℕ}
    (h : (successors G (base+s) s x).max = (base+s+w : ℕ)) :
    (successors G base (s+s) x).max = (base+s+w : ℕ) := by
  rw [split_successors]
  apply le_antisymm
  · apply Finset.max_le
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · have hz' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hz).1).2
      exact WithBot.coe_le_coe.mpr (by omega)
    · simpa only [h] using Finset.le_max hz
  · exact Finset.le_max (Finset.mem_union_right _ (Finset.mem_of_max h))

theorem join_models {G : OrderedGraph ℕ} {base : ℕ} {A : Arrays} {L R : Internal}
    (hX : G.Capped) (hC : Crossing G base A) (hM : Offset.Models G base A)
    (hL : Models G base A.side L) (hR : Models G (base+A.side) A.side R) :
    Models G base (A.side+A.side) (join A L R).out := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x z hx hz
    by_cases hLeft : x < A.side
    · rw [first_join_left _ _ _ hLeft,split_predecessors,predecessor_right_empty hLeft,Finset.union_empty]
      by_cases hZ : z < A.side
      · exact hL.first hLeft hZ
      · constructor
        · exact fun h => (hZ (hL.first_bound hLeft h)).elim
        · intro h
          have hRange := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_of_min h)).1).2
          exact (hZ (by omega)).elim
    · let y := x-A.side
      have hy : y < A.side := by omega
      have hY : x = A.side+y := by omega
      rw [hY,first_join_right _ _ _ hy]
      cases hG : A.g y with
      | none =>
        have he : predecessors G base A.side (base+A.side+y) = ∅ := no_last_across hM hy hG
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
        rw [← Nat.add_assoc,split_predecessors,he,Finset.empty_union]
        exact shifted_first hR hy
      | some g =>
        obtain ⟨w,hw,hW,hPre⟩ := active_first hM hX hy (hC.last_bound hy hG) hG
        have hAll := first_union_active hw hPre
        simp only [Option.isSome_some,ite_true,hW,← Nat.add_assoc,hAll,Option.some.injEq,WithTop.coe_inj]
        omega
  · intro x z hx hz
    by_cases hLeft : x < A.side
    · rw [last_join_left _ _ _ hLeft]
      cases hF : A.f x with
      | none =>
        have he : successors G (base+A.side) A.side (base+x) = ∅ := no_first_across hM hLeft hF
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
        rw [split_successors,he,Finset.union_empty]
        by_cases hZ : z < A.side
        · exact hL.last hLeft hZ
        · constructor
          · exact fun h => (hZ (hL.last_bound hLeft h)).elim
          · intro h
            have hRange := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_of_max h)).1).2
            exact (hZ (by omega)).elim
      | some f =>
        obtain ⟨w,hw,hW,hPost⟩ := active_last hM hX hLeft (hC.first_bound hLeft hF) hF
        have hAll := last_union_active hPost
        simp only [Option.isSome_some,ite_true,hW,hAll,Option.map_some,Option.some.injEq,WithBot.coe_inj]
        omega
    · let y := x-A.side
      have hy : y < A.side := by omega
      have hY : x = A.side+y := by omega
      rw [hY,last_join_right _ _ _ hy,← Nat.add_assoc,split_successors,successor_left_empty,Finset.empty_union]
      exact shifted_last hR hy
  · intro x z hx h
    by_cases hLeft : x < A.side
    · rw [first_join_left _ _ _ hLeft] at h
      have hZ := hL.first_bound hLeft h
      omega
    · let y := x-A.side
      have hy : y < A.side := by omega
      have hY : x = A.side+y := by omega
      rw [hY,first_join_right _ _ _ hy] at h
      cases hG : A.g y with
      | none =>
        simp only [hG,Option.isSome_none,Bool.false_eq_true,ite_false,Option.map_eq_some_iff] at h
        obtain ⟨w,hW,rfl⟩ := h
        exact Nat.add_lt_add_left (hR.first_bound hy hW) _
      | some g =>
        obtain ⟨w,hw,hW,_⟩ := active_first hM hX hy (hC.last_bound hy hG) hG
        simp only [hG,Option.isSome_some,ite_true,hW,Option.some.injEq] at h
        omega
  · intro x z hx h
    by_cases hLeft : x < A.side
    · rw [last_join_left _ _ _ hLeft] at h
      cases hF : A.f x with
      | none =>
        simp only [hF,Option.isSome_none,Bool.false_eq_true,ite_false] at h
        have hZ := hL.last_bound hLeft h
        omega
      | some f =>
        obtain ⟨w,hw,hW,_⟩ := active_last hM hX hLeft (hC.first_bound hLeft hF) hF
        simp only [hF,Option.isSome_some,ite_true,hW,Option.map_some,Option.some.injEq] at h
        omega
    · let y := x-A.side
      have hy : y < A.side := by omega
      have hY : x = A.side+y := by omega
      rw [hY,last_join_right _ _ _ hy,Option.map_eq_some_iff] at h
      obtain ⟨w,hW,rfl⟩ := h
      exact Nat.add_lt_add_left (hR.last_bound hy hW) _

end
end ConvexLean.CutSchedule.Inside
