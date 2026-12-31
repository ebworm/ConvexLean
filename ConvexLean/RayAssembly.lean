import ConvexLean.RayRows
import ConvexLean.RayMerge

/-! Linear table assembly once the supporting bridge of the cut is known. -/
noncomputable section
namespace ConvexLean.RayAssembly

open RayOracle RayRows
variable {V : Type*} [LinearOrder V]

def mergeKeys (left right : List ℝ) (beta : Option ℝ) : Cost.Counted (List ℝ) :=
  let children := RayMerge.merge left right
  let result := RayMerge.merge children.out beta.toList
  ⟨result.out, children.steps + result.steps + 4⟩

theorem mergeKeys_spec (lk rk : List ℝ) (beta : Option ℝ)
    (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·)) :
    (mergeKeys lk rk beta).out.Pairwise (· < ·) ∧
      (mergeKeys lk rk beta).out.toFinset = lk.toFinset ∪ rk.toFinset ∪ beta.toList.toFinset ∧
      (mergeKeys lk rk beta).out.length ≤ lk.length + rk.length + 1 ∧
      (mergeKeys lk rk beta).steps ≤ 32 * (lk.length + rk.length) + 28 := by
  have hBeta : beta.toList.Pairwise (· < ·) := by cases beta <;> simp
  have hBetaLen : beta.toList.length ≤ 1 := by cases beta <;> simp
  obtain ⟨hOrd, hSet, hCost⟩ := RayMerge.merge_spec lk rk hLK hRK
  obtain ⟨hOrd', hSet', hCost'⟩ := RayMerge.merge_spec (RayMerge.merge lk rk).out beta.toList hOrd hBeta
  have hLen := RayMerge.merge_length_le lk rk hLK hRK
  have hLen' := RayMerge.merge_length_le (RayMerge.merge lk rk).out beta.toList hOrd hBeta
  refine ⟨hOrd', hSet'.trans ?_, ?_, ?_⟩
  · rw [hSet]
  · change (RayMerge.merge (RayMerge.merge lk rk).out beta.toList).out.length ≤ _
    omega
  · simp only [mergeKeys]
    omega

def assembleLinear (left right : Table V) (beta : Option ℝ) (lk rk : List ℝ)
    (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·)) :
    Cost.Counted (List ℝ × Table V) :=
  let parent := mergeKeys lk rk beta
  let hn := ((mergeKeys_spec lk rk beta hLK hRK).1.imp (fun h => h.ne) : parent.out.Nodup)
  let rows := linearRows left right beta parent.out lk rk
  ⟨(parent.out, .branch ⟨(parent.out : Multiset ℝ), hn⟩ rows.out left right),
    parent.steps + rows.steps + 16⟩

theorem assembleLinear_steps (left right : Table V) (beta : Option ℝ)
    (lk rk : List ℝ) (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·)) :
    (assembleLinear left right beta lk rk hLK hRK).steps ≤ 128 * (lk.length + rk.length + 1) := by
  obtain ⟨_, _, hLen, hMerge⟩ := mergeKeys_spec lk rk beta hLK hRK
  have hRows := linearRows_steps left right beta (mergeKeys lk rk beta).out lk rk
  simp only [assembleLinear]
  omega

theorem assembleLinear_valid (T : RaySearch.Terrain V) (left right : Table V) (beta : Option ℝ)
    (lk rk : List ℝ) (hLK : lk.Pairwise (· < ·)) (hRK : rk.Pairwise (· < ·))
    (hLKeys : lk.toFinset = left.marks) (hRKeys : rk.toFinset = right.marks)
    (hl : left.Valid T) (hr : right.Valid T)
    (hSep : ∀ u ∈ left.vertices, ∀ v ∈ right.vertices, u < v)
    (hBeta : BridgeOK T left.vertices right.vertices beta) :
    let output := (assembleLinear left right beta lk rk hLK hRK).out
    output.1.Pairwise (· < ·) ∧ output.1.toFinset = output.2.marks ∧ output.2.Valid T := by
  intro output
  let parent := (mergeKeys lk rk beta).out
  have hSorted : parent.Pairwise (· < ·) := (mergeKeys_spec lk rk beta hLK hRK).1
  have hn : parent.Nodup := hSorted.imp (fun h => h.ne)
  let marks : Finset ℝ := ⟨(parent : Multiset ℝ), hn⟩
  let rows := (linearRows left right beta parent lk rk).out
  have hSet : parent.toFinset = marks := (List.toFinset_eq hn).symm
  have hMarks : parent.toFinset = mergedMarks left right beta := by
    rw [(mergeKeys_spec lk rk beta hLK hRK).2.1, hLKeys, hRKeys]
    rfl
  change parent.Pairwise (· < ·) ∧ parent.toFinset = marks ∧
    (Table.branch marks rows left right).Valid T
  refine ⟨hSorted, hSet, hl, hr, hSep, ?_, ?_⟩
  · have hTransfer := transfer_out left right beta parent lk rk hSorted hLK hRK hMarks hLKeys hRKeys
    simp only [rows, linearRows, hTransfer, List.size_toArray, List.length_cons, List.length_map]
    rfl
  · intro lam
    rw [← hSet, hMarks]
    rw [linearRows_lookup left right beta parent lk rk hSorted hLK hRK hMarks hLKeys hRKeys lam]
    exact ⟨pickWinner_spec hSep hBeta (left.lookup_spec T hl lam) (right.lookup_spec T hr lam), rfl, rfl⟩

end ConvexLean.RayAssembly
