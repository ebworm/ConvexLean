import ConvexLean.AreaIndependentRound
import ConvexLean.PilotCount

/-! The low-degree deletion pass on a straight-line planar edge set. -/
namespace ConvexLean.AreaPointLocation

open scoped BigOperators

variable {n : ℕ}

private def bothDirections (edges : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  edges ∪ edges.image Prod.swap

def meshNeighbors (edges : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  ((bothDirections edges).filter fun e => e.1 = v).image Prod.snd

theorem mem_meshNeighbors (edges : Finset (Fin n × Fin n)) (u v : Fin n) :
    v ∈ meshNeighbors edges u ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, hb⟩ := Finset.mem_image.mp h
    obtain ⟨hBoth, ha⟩ := Finset.mem_filter.mp hab
    change a = u at ha
    change b = v at hb
    subst a
    subst b
    rcases Finset.mem_union.mp hBoth with hv | hv
    · exact Or.inl hv
    · obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hv
      have hSwap := congrArg Prod.swap he
      rw [Prod.swap_swap] at hSwap
      change z = (v, u) at hSwap
      exact Or.inr (hSwap ▸ hz)
  · intro h
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact h.elim (fun he => Finset.mem_union_left _ he)
      (fun he => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, u), he, rfl⟩))

theorem meshNeighbors_symmetric (edges : Finset (Fin n × Fin n)) (u v : Fin n) :
    v ∈ meshNeighbors edges u ↔ u ∈ meshNeighbors edges v := by
  rw [mem_meshNeighbors, mem_meshNeighbors, or_comm]

theorem sum_meshDegrees_le (edges : Finset (Fin n × Fin n)) :
    (∑ u, (meshNeighbors edges u).card) ≤ 2 * edges.card := by
  classical
  let arcs := bothDirections edges
  have hCount (u : Fin n) : (meshNeighbors edges u).card = (arcs.filter fun e => e.1 = u).card := by
    change ((arcs.filter fun e => e.1 = u).image Prod.snd).card = _
    apply Finset.card_image_of_injOn
    intro a ha b hb hSame
    have hA := (Finset.mem_filter.mp ha).2
    have hB := (Finset.mem_filter.mp hb).2
    exact Prod.ext (hA.trans hB.symm) hSame
  simp only [hCount]
  rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc
    arcs.card ≤ edges.card + (edges.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ 2 * edges.card := by have hc := Finset.card_image_le (f := Prod.swap) (s := edges); omega

theorem planar_mesh_degree_bound_with_boundary (P : Input n) (edges : Finset (Fin n × Fin n)) (free : Finset (Fin n))
    (hx : Function.Injective fun v => (P.pt v).1)
    (hRight : ∀ e ∈ edges, (P.pt e.1).1 < (P.pt e.2).1) (hEmbedded : Pilot.NoCrossing P edges)
    (fixedCount : ℕ) (hProtected : n ≤ free.card + fixedCount) (hEnough : 6 * fixedCount ≤ free.card) :
    (∑ v ∈ free, (meshNeighbors edges v).card) ≤ 7 * free.card := by
  have hSum := sum_meshDegrees_le edges
  have hEdges := Pilot.edge_card_le_three_mul P edges hx hRight hEmbedded
  have hFree := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ free)
    (f := fun v => (meshNeighbors edges v).card) (fun _ _ _ => Nat.zero_le _)
  omega

theorem planar_mesh_degree_bound (P : Input n) (edges : Finset (Fin n × Fin n)) (free : Finset (Fin n))
    (hx : Function.Injective fun v => (P.pt v).1)
    (hRight : ∀ e ∈ edges, (P.pt e.1).1 < (P.pt e.2).1) (hEmbedded : Pilot.NoCrossing P edges)
    (hProtected : n ≤ free.card + 3) (hEnough : 18 ≤ free.card) :
    (∑ v ∈ free, (meshNeighbors edges v).card) ≤ 7 * free.card :=
  planar_mesh_degree_bound_with_boundary P edges free hx hRight hEmbedded 3 hProtected hEnough

theorem selectPlanarMesh_verified (P : Input n) (edges : Finset (Fin n × Fin n))
    (next : Fin n → Array (Fin n)) (active : Fin n → Bool)
    (hRows : ∀ u, (next u).toList.toFinset = meshNeighbors edges u)
    (hNodup : ∀ u, (next u).toList.Nodup)
    (hx : Function.Injective fun v => (P.pt v).1)
    (hRight : ∀ e ∈ edges, (P.pt e.1).1 < (P.pt e.2).1) (hEmbedded : Pilot.NoCrossing P edges)
    (hProtected : n ≤ (Finset.univ.filter fun v => active v).card + 3)
    (hEnough : 18 ≤ (Finset.univ.filter fun v => active v).card) :
    let r := selectLowDegree next active
    let current := Finset.univ.filter fun v => active v
    let removed := r.out.toFinset
    removed ⊆ current ∧ Independent (meshNeighbors edges) removed ∧
      32 * (current \ removed).card ≤ 31 * current.card ∧ r.steps ≤ 210 * n + 8 := by
  have hSize (u : Fin n) : (next u).size = (meshNeighbors edges u).card := by
    rw [← hRows, List.toFinset_card_of_nodup (hNodup u), Array.length_toList]
  have hSym (u v : Fin n) (hIn : u ∈ (next v).toList) : v ∈ (next u).toList := by
    have hu : u ∈ meshNeighbors edges v := by rw [← hRows]; exact List.mem_toFinset.mpr hIn
    apply List.mem_toFinset.mp
    rw [hRows]
    exact (meshNeighbors_symmetric edges v u).mp hu
  have hMean := planar_mesh_degree_bound P edges (Finset.univ.filter fun v => active v)
    hx hRight hEmbedded hProtected hEnough
  have h := selectLowDegree_verified next active hSym (by simpa only [hSize] using hMean)
  simpa only [hRows] using h

end ConvexLean.AreaPointLocation
