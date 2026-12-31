import ConvexLean.AreaUpperCapEligibility
import ConvexLean.AreaUpperCapTapeSpec

/-! The recursive state stores a filtered cap tape. Its size is
bounded by the stored pieces and two crossing hints per physical row. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)
open scoped Classical BigOperators

def capRequestMarker {n : Nat} (request : UpperCapRequest n) : UpperMergeMarker n :=
  ⟨request.1, .childCap request.2⟩

theorem capRequestMarker_injective {n : Nat} : Function.Injective (@capRequestMarker n) := by
  intro a b h
  have hTime := congrArg UpperMergeMarker.ordinate h
  have hOwner := congrArg UpperMergeMarker.job h
  exact Prod.ext hTime (UpperMergeJob.childCap.inj hOwner)

def prepareBoundedUpperCapTape {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (tape : List (UpperMergeMarker n)) :
    Counted (List (UpperMergeMarker n)) :=
  let requests := expandUpperCapRequests tape
  let hints := prepareUpperCapHints rows.toList
  let selected := runUpperCapFilter hints.out.toArray requests.out ⟨rows, Array.replicate n none⟩
  ⟨selected.out.2.map capRequestMarker, requests.steps + hints.steps + selected.steps +
    8 * rows.size + 16 * selected.out.2.length + 12⟩

theorem upperCapHints_lookup {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (i : Fin n) :
    let hints := (prepareUpperCapHints rows.toList).out.toArray
    let row := rows.getD i.val (emptyBoundaryCursor _)
    hints.getD i.val (none, none) = (row.remaining.head?.bind upperCapRootHint, row.remaining.getLast?.bind upperCapRootHint) := by
  have hi : i.val < rows.size := i.isLt.trans_eq hRows.symm
  have hPlan := (prepareUpperCapHints_verified rows.toList).1
  have hHint : i.val < (prepareUpperCapHints rows.toList).out.toArray.size := by
    simpa only [hPlan, List.size_toArray, List.length_map, Array.length_toList] using hi
  dsimp only
  rw [← Array.getElem_eq_getD (h := hi), ← Array.getElem_eq_getD (h := hHint)]
  simp [hPlan, List.getElem_map]

theorem prepareBoundedUpperCapTape_verified {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n)
    (tape : List (UpperMergeMarker n)) (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate)) :
    let hints := (prepareUpperCapHints rows.toList).out.toArray
    let result := prepareBoundedUpperCapTape rows tape
    result.out.Pairwise (fun a b => a.ordinate ≤ b.ordinate) ∧ result.out.Nodup ∧
      (∀ m ∈ result.out, ∃ i, m.job = .childCap i) ∧
      (∀ i y, (⟨y, .childCap i⟩ : UpperMergeMarker n) ∈ result.out ↔
        (∃ m ∈ tape, m.ordinate = y ∧ m.job.mentions i) ∧
        upperCapFilterMatch hints (boundaryCursorAt rows y i) (y, i) = true) ∧
      result.steps ≤ 8 * (rows.toList.map (fun row => row.remaining.length)).sum + 12 * indexedBoundaryWork n rows +
        1088 * tape.length + 68 * n + 24 := by
  let requests := expandUpperCapRequests tape
  let hints := prepareUpperCapHints rows.toList
  let state : UpperCapFilterState n := ⟨rows, Array.replicate n none⟩
  let selected := runUpperCapFilter hints.out.toArray requests.out state
  obtain ⟨hReqOrd, hReqMem, hReqLen, hReqWork⟩ := expandUpperCapRequests_verified tape hSorted
  obtain ⟨hSublist, hNodup, hMember⟩ := runUpperCapFilter_verified hints.out.toArray rows hRows requests.out hReqOrd
  have hSelectedWork := (runUpperCapFilter_work hints.out.toArray requests.out state hRows (by simp [state])).2.2
  have hHintsWork := (prepareUpperCapHints_verified rows.toList).2
  dsimp only
  simp only [prepareBoundedUpperCapTape]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (List.pairwise_map.mpr (hReqOrd.sublist hSublist))
  · exact hNodup.map capRequestMarker_injective
  · intro m hm
    obtain ⟨request, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨request.2, rfl⟩
  · intro i y
    change capRequestMarker ((y, i) : UpperCapRequest n) ∈ selected.out.2.map capRequestMarker ↔ _
    have hMap : capRequestMarker ((y, i) : UpperCapRequest n) ∈ selected.out.2.map capRequestMarker ↔ (y, i) ∈ selected.out.2 := by
      constructor
      · intro hm
        obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
        exact capRequestMarker_injective he ▸ hr
      · intro hm
        exact List.mem_map.mpr ⟨_, hm, rfl⟩
    rw [hMap, hMember (y, i), hReqMem (y, i)]
  · have hSelectedLen : selected.out.2.length ≤ requests.out.length := hSublist.length_le
    change requests.steps + hints.steps + selected.steps + 8 * rows.size + 16 * selected.out.2.length + 12 ≤ _
    change selected.steps + 12 * indexedBoundaryWork n selected.out.1.rows =
      12 * indexedBoundaryWork n rows + 248 * requests.out.length + 4 at hSelectedWork
    change hints.steps = 8 * (rows.toList.map (fun row => row.remaining.length)).sum + 60 * rows.toList.length + 4 at hHintsWork
    change requests.steps = 32 * tape.length + 4 at hReqWork
    change requests.out.length ≤ 4 * tape.length at hReqLen
    rw [Array.length_toList, hRows] at hHintsWork
    rw [hRows]
    omega

end ConvexLean.AreaEnvelope
