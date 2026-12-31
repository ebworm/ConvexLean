import ConvexLean.CutMarkOrder
import ConvexLean.CutMarkGeometry
import Mathlib.Data.Fin.VecNotation

/-! The eight chronological traces cover the marks of the executable cut sweep. -/
namespace ConvexLean.CutSchedule.CutMarkCover

open OccupiedCells VisibleGroupCosts CutMarkOrder CutMarkGeometry OfflineTimeTree

def sourceOrder (s : Finset ℕ) (rev : Bool) : List ℕ :=
  if rev then s.sort.reverse else s.sort

noncomputable def sourceTrace (A : Arrays) (kind : Kind) (s : Finset ℕ) (rev : Bool)
    (point : ℕ → Mark) : List Mark :=
  trace A kind ((sourceOrder s rev).map point)

theorem source_mem {A : Arrays} {kind : Kind} {s : Finset ℕ} {rev : Bool}
    {point : ℕ → Mark} {m : Mark} {u : ℕ} (hu : u ∈ s)
    (hAt : At A kind (point u) m.1) (hKey : m.2 = (point u).2) :
    m ∈ sourceTrace A kind s rev point := by
  have hm : u ∈ sourceOrder s rev := by cases rev <;> simpa [sourceOrder]
  exact trace_mem.mpr ⟨_,List.mem_map_of_mem hm,hAt,hKey⟩

theorem source_length (A : Arrays) (kind : Kind) (s : Finset ℕ) (rev : Bool) (point : ℕ → Mark) :
    (sourceTrace A kind s rev point).length ≤ s.card := by
  apply (trace_length A kind _).trans_eq
  cases rev <;> simp [sourceOrder]

noncomputable def leftMarks (A : Arrays) (h j : ℕ) : Fin 2 → List Mark :=
  ![sourceTrace A .initial (group A (leftActive A) (leftReach A) h j) false (fun x => (F A x,x)),
    sourceTrace A .change (group A (leftActive A) (leftReach A) h j) false (fun x => (F A x,R A x))]

noncomputable def rightMarks (A : Arrays) (h j : ℕ) : Fin 3 → List Mark :=
  ![sourceTrace A .split (group A (right A) (rightReach A) h j) false (fun y => (y,G' A y)),
    sourceTrace A .split (group A (right A) (rightReach A) h j) true (fun y => (L A y,G' A y)),
    sourceTrace A .split (group A (right A) (rightReach A) h j) true (fun y => (L A y,G' A y+1))]

noncomputable def extraMarks (A : Arrays) : Fin 4 → List Mark :=
  ![sourceTrace A .change (c2Sources A) false (fun y => (y+1,(A.a y).getD A.side)),
    sourceTrace A .split (s2Sources A) true (fun x => ((A.b x).getD A.side,x-1)),
    sourceTrace A .split (s2Sources A) true (fun x => ((A.b x).getD A.side,x)),
    sourceTrace A .split (Finset.range A.side) false (fun y => (y,0))]

def Grouped {c : ℕ} (A : Arrays) (marks : ℕ → ℕ → Fin c → List Mark) (m : Mark) : Prop :=
  ∃ h ≤ VisibleSweep.height A, ∃ j < 2^h, ∃ i, m ∈ marks h j i

theorem left_grouped {A : Arrays} {m : Mark} {u : ℕ} (hu : u < A.side)
    (hf : F A u < A.side)
    (hAt : At A .initial (F A u,u) m.1 ∧ m.2 = u ∨
      At A .change (F A u,R A u) m.1 ∧ m.2 = R A u) :
    Grouped A (leftMarks A) m := by
  have hActive : u ∈ leftActive A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,hf⟩
  obtain ⟨h,hh,j,hj,hm⟩ := group_cover A (leftActive A) (leftReach A) (hu.trans_le (side_le A)) hActive
  rcases hAt with ⟨ha,hk⟩ | ⟨ha,hk⟩
  · exact ⟨h,hh,j,hj,0, source_mem hm ha hk⟩
  · exact ⟨h,hh,j,hj,1, source_mem hm ha hk⟩

theorem right_grouped {A : Arrays} {m : Mark} {u : ℕ} (hu : u < A.side)
    (hg : G' A u < A.side)
    (hAt : At A .split (u,G' A u) m.1 ∧ m.2 = G' A u ∨
      At A .split (L A u,G' A u) m.1 ∧ m.2 = G' A u ∨
      At A .split (L A u,G' A u+1) m.1 ∧ m.2 = G' A u+1) :
    Grouped A (rightMarks A) m := by
  have hActive : u ∈ right A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,Nat.zero_le _,hg⟩
  obtain ⟨h,hh,j,hj,hm⟩ := group_cover A (right A) (rightReach A) (hu.trans_le (side_le A)) hActive
  rcases hAt with ⟨ha,hk⟩ | ⟨ha,hk⟩ | ⟨ha,hk⟩
  · exact ⟨h,hh,j,hj,0, source_mem hm ha hk⟩
  · exact ⟨h,hh,j,hj,1, source_mem hm ha hk⟩
  · exact ⟨h,hh,j,hj,2, source_mem hm ha hk⟩

theorem cover {A : Arrays} (hG : ∀ y x, A.g y = some x → x < A.side) {m : Mark}
    (hm : m ∈ marks (fun i => (program A).out.toArray[i]?) 0 (padHeight A.side)) :
    Grouped A (leftMarks A) m ∨ Grouped A (rightMarks A) m ∨ ∃ i, m ∈ extraMarks A i := by
  obtain ⟨kind,pos,op,ht,hPos,hPhase,hKey⟩ := (mark_iff A m).mp hm
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp ht
  have hOp : op ∈ (program A).out := List.mem_iff_getElem.mpr ⟨_,hi,he⟩
  have hmKey := program_mark_bound hG hOp hKey
  have row := (program_mem A).mp hOp
  cases op with
  | write y x flag =>
    have hY : y < A.side := row.1
    have hk : m.2 = x := by simpa [keysAt] using hKey
    cases flag with
    | true =>
      cases kind <;> simp [phases,Operation.phase] at hPhase
      have hGen := keys_generated hY (row_initial_iff.mp row.2)
      obtain ⟨hx,hf⟩ := generated_initial hGen
      have hF : F A x = y := by simp [F,hf]
      have hAt : At A .initial (y,x) m.1 := ⟨_,ht,rfl,rfl,by simp [keysAt]⟩
      exact Or.inl (left_grouped hx (by simpa [hF] using hY) (Or.inl ⟨by simpa [hF] using hAt,hk⟩))
    | false =>
      cases kind <;> simp [phases,Operation.phase] at hPhase
      have hGen := keys_generated hY (row_change_iff.mp row.2)
      have hAt : At A .change (y,x) m.1 := ⟨_,ht,rfl,rfl,by simp [keysAt]⟩
      rcases generated_change hGen with ⟨z,hz,hf,hr⟩ | ⟨z,hz,hy,ha⟩
      · have hF : F A z = y := by simp [F,hf]
        have hR : R A z = x := by simp [R,hr]
        exact Or.inl (left_grouped hz (by simpa [hF] using hY) (Or.inr ⟨by simpa [hF,hR] using hAt,hk.trans hR.symm⟩))
      · have hX : x < A.side := by simpa [hk] using hmKey
        have hSource : z ∈ c2Sources A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz,by simp [ha,hX]⟩
        refine Or.inr (Or.inr ⟨0,source_mem hSource ?_ ?_⟩)
        · simpa [ha,hy] using hAt
        · simpa [ha] using hk
  | query y lo hi =>
    cases kind <;> simp [phases,Operation.phase] at hPhase
    have hY : y < A.side := row.1
    obtain ⟨last,hg,hQ⟩ := row_query_iff.mp row.2
    change A.g y = some last at hg
    have hgB := hG y last hg
    have hLoHi : lo < hi := operation_well hOp
    have hLe : lo ≤ hi-1 := by omega
    have hEnds := partition_endpoint_sources y (last+1) _ hQ
    have hBound {x : ℕ} (hx : x ∈ keysOf .split (eventsAt A y)) := generated_split (keys_generated hY hx)
    have hK : m.2 = lo ∨ m.2 = hi-1 := by
      simpa [keysAt,squash_mem,min_eq_left hLe,max_eq_right hLe] using hKey
    have hAt (x : ℕ) (hx : x = lo ∨ x = hi-1) : At A .split (y,x) m.1 :=
      ⟨_,ht,rfl,rfl,by simpa [keysAt,squash_mem,min_eq_left hLe,max_eq_right hLe] using hx⟩
    rcases hK with hLow | hHigh
    · rcases hEnds.1 with h0 | hb
      · refine Or.inr (Or.inr ⟨3,source_mem (Finset.mem_range.mpr hY) ?_ ?_⟩)
        · simpa [h0] using hAt lo (Or.inl rfl)
        · simpa [h0] using hLow
      · rcases hBound hb with ⟨z,hz,gz,hl,hgz,hEq⟩ | ⟨hX,hb⟩
        · refine Or.inr (Or.inl (right_grouped hz (by simpa [G',hgz] using hG z gz hgz) (Or.inr (Or.inr ⟨?_,?_⟩))))
          · simpa [L,G',hl,hgz,hEq] using hAt lo (Or.inl rfl)
          · simpa [G',hgz,hEq] using hLow
        · have hSource : lo ∈ s2Sources A :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hX,by simp [hb,hY]⟩
          exact Or.inr (Or.inr ⟨2,source_mem hSource (by simpa [hb] using hAt lo (Or.inl rfl)) hLow⟩)
    · rcases hEnds.2 with he | hb
      · have hEq : hi-1 = last := by omega
        refine Or.inr (Or.inl (right_grouped hY (by simpa [G',hg] using hgB) (Or.inl ⟨?_,?_⟩)))
        · simpa [G',hg,hEq] using hAt (hi-1) (Or.inr rfl)
        · simpa [G',hg,hEq] using hHigh
      · rcases hBound hb with ⟨z,hz,gz,hl,hgz,hEq⟩ | ⟨hX,hb⟩
        · have hgz' : hi-1 = gz := by omega
          refine Or.inr (Or.inl (right_grouped hz (by simpa [G',hgz] using hG z gz hgz) (Or.inr (Or.inl ⟨?_,?_⟩))))
          · simpa [L,G',hl,hgz,hgz'] using hAt (hi-1) (Or.inr rfl)
          · simpa [G',hgz,hgz'] using hHigh
        · have hSource : hi ∈ s2Sources A :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hX,by simp [hb,hY]⟩
          exact Or.inr (Or.inr ⟨1,source_mem hSource (by simpa [hb] using hAt (hi-1) (Or.inr rfl)) hHigh⟩)

end ConvexLean.CutSchedule.CutMarkCover
