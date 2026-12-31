import ConvexLean.AreaFinestMesh
import ConvexLean.AreaHullEdgeDirection

/-! Actual stored hull edge rows give the linear triangle budget and the
aggregate logarithmic construction rate for the finest mesh. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open AreaPointLocation (Node meshNeighbors)
open AreaBuckets (Write)
open Cost (Counted)
open scoped Classical BigOperators

private theorem hullRows_toList {n : Nat} (rows : Vector HullCellInput n) :
    rows.toList = (List.finRange n).map rows.get := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_finRange, Vector.getElem_toList] <;> rfl

def prepareIndexedHullMesh {n : Nat} (r : ℝ) (rows : Vector HullCellInput n) : Counted (Array (Node Write)) :=
  let mesh := prepareFinestAreaMesh r rows.toList
  ⟨mesh.out, mesh.steps + 8 * n + 4⟩

theorem prepareIndexedHullMesh_budget {n : Nat} (r : ℝ) (rows : Vector HullCellInput n)
    (lift : Fin n → Lift) (hX : Function.Injective fun i => (lift i).1.1)
    (edges : Finset (Fin n × Fin n)) (hRight : ∀ e ∈ edges, (lift e.1).1.1 < (lift e.2).1.1)
    (hEdge : ∀ e ∈ edges, ExposedIncident (Set.range lift) (lift e.1) (lift e.2))
    (hRows : ∀ i, (rows.get i).incident.toFinset = (meshNeighbors edges i).image lift)
    (hNoDup : ∀ i, (rows.get i).incident.Nodup) :
    (prepareIndexedHullMesh r rows).out.size ≤ 68 * n ∧
    (prepareIndexedHullMesh r rows).steps ≤ (31616 * ((12 * n + 2).log2 + 5) + 1472) * n + 16 := by
  have hLift : Function.Injective lift := fun _ _ h => hX (congrArg (fun z : Lift => z.1.1) h)
  have hEach (i : Fin n) : (rows.get i).incident.length = (meshNeighbors edges i).card := by
    rw [← List.toFinset_card_of_nodup (hNoDup i), hRows, Finset.card_image_of_injective _ hLift]
  have hSum : hullDegreeSum rows.toList = ∑ i, (meshNeighbors edges i).card := by
    rw [hullDegreeSum, hullRows_toList, List.map_map]
    simp only [Function.comp_def, hEach]
    have hSet : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hSet]
  have hDeg : hullDegreeSum rows.toList ≤ 12 * n := by
    rw [hSum]
    exact exposedHullEdge_degree_sum_le lift hX edges hRight hEdge
  obtain ⟨hSize, hSteps⟩ := prepareFinestAreaMesh_budget r rows.toList n (by simp) hDeg
  refine ⟨hSize, ?_⟩
  change (prepareFinestAreaMesh r rows.toList).steps + 8 * n + 4 ≤ _
  rw [Nat.add_mul] at hSteps ⊢
  omega

end ConvexLean.AreaEnvelope
