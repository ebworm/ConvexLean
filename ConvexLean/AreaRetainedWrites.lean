import ConvexLean.AreaRecursiveUpperHull
import ConvexLean.AreaRetainedDirectory

/-! Materialize the compact physical writes in the same order as the relabeled directory. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

def compactRetainedWrites (ws : List Write) (rank : RetainedRanks ws.length) : Counted (List Write) :=
  let writes := indexedWrites ws
  ⟨rank.old.toList.map (fun i => writes.get i), 12 * rank.old.size + 4⟩

theorem compactRetainedWrites_length (ws : List Write) (rank : RetainedRanks ws.length) :
    (compactRetainedWrites ws rank).out.length = rank.old.size := by
  simp [compactRetainedWrites]

theorem compactRetainedWrites_get (ws : List Write) (rank : RetainedRanks ws.length) (i : Fin rank.old.size) :
    let kept := (compactRetainedWrites ws rank).out
    let new : Fin kept.length := ⟨i.val, by rw [compactRetainedWrites_length]; exact i.isLt⟩
    (indexedWrites kept).get new = (indexedWrites ws).get (rank.oldIndex i) := by
  intro kept new
  rw [indexedWrites_get]
  change (rank.old.toList.map fun j => (indexedWrites ws).get j)[i.val] = _
  rw [List.getElem_map, Array.getElem_toList]
  rfl

theorem compactRetainedWrites_sublist (ws : List Write) (mask : Vector Bool ws.length) :
    (compactRetainedWrites ws (prepareRetainedRanks mask).out).out.Sublist ws := by
  let read := fun i : Fin ws.length => (indexedWrites ws).get i
  have hReads : (List.finRange ws.length).map read = ws := by
    apply List.ext_getElem
    · simp
    · intro i hi hws
      simp only [List.getElem_map, List.getElem_finRange, read, indexedWrites_get]
      rfl
  have hSelected := (List.filter_sublist (p := fun i : Fin ws.length => mask[i.val]) (l := List.finRange ws.length)).map read
  rw [hReads] at hSelected
  simpa [compactRetainedWrites, prepareRetainedRanks, read] using hSelected

theorem compactRetainedWrites_sites (ws : List Write) (rank : RetainedRanks ws.length) :
    liftedSites (compactRetainedWrites ws rank).out =
      (fun i => ((indexedWrites ws).get i).lift) '' (rank.activeBlock : Set (Fin ws.length)) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hi
    have hIndex : j < rank.old.size := by simpa using hj
    exact ⟨i, Finset.mem_image.mpr ⟨⟨j, hIndex⟩, Finset.mem_univ _, hjEq⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨(indexedWrites ws).get (rank.oldIndex j), List.mem_map.mpr ⟨rank.oldIndex j, ?_, rfl⟩, rfl⟩
    exact List.getElem_mem (show j.val < rank.old.toList.length by simpa using j.isLt)

end ConvexLean.AreaBuckets
