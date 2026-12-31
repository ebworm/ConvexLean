import ConvexLean.AreaFanPartition
import ConvexLean.AreaLocationShrink

/-! Assemble one point-location level from independent cavity replacements. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)

variable {α : Type*}

structure CavityPatch (α : Type*) where
  triangles : List Triangle
  children : List ℕ
  label : α

def CavityPatch.nodes (patch : CavityPatch α) : List (Node α) :=
  patch.triangles.map fun t => ⟨t, patch.label, patch.children⟩

def CavityPatch.oldRegion (patch : CavityPatch α) (fine : Array (Node α)) : Set Point :=
  {q | ∃ j ∈ patch.children, ∃ w, fine[j]? = some w ∧ q ∈ w.triangle.closed}

structure CavityPatch.Valid (patch : CavityPatch α) (fine : Array (Node α)) : Prop where
  region : triangleRegion patch.triangles = patch.oldRegion fine
  separated : SeparatedTriangles patch.triangles
  inRange : ∀ j ∈ patch.children, j < fine.size

private def linkedApart (a b : Node α) : Prop :=
  ∀ j ∈ a.children, j ∈ b.children → Disjoint (interior a.triangle.closed) (interior b.triangle.closed)

private theorem cavity_nodes_pairwise (fine : Array (Node α)) (patches : List (CavityPatch α))
    (hValid : ∀ p ∈ patches, p.Valid fine)
    (hChildren : patches.Pairwise fun p q => Disjoint p.children.toFinset q.children.toFinset) :
    (patches.flatMap CavityPatch.nodes).Pairwise linkedApart := by
  classical
  induction patches with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨hCross, hRest⟩ := List.pairwise_cons.mp hChildren
    simp only [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih (fun q hq => hValid q (List.mem_cons_of_mem _ hq)) hRest, ?_⟩
    · rw [CavityPatch.nodes, List.pairwise_map]
      exact (hValid p List.mem_cons_self).separated.imp fun h _ _ _ => h
    · intro a ha b hb j hja hjb
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
      exact (Finset.disjoint_left.mp (hCross q hq) (List.mem_toFinset.mpr hja) (List.mem_toFinset.mpr hjb)).elim

def assembleCavities (patches : List (CavityPatch α)) : Counted (Array (Node α)) :=
  let nodes := patches.flatMap CavityPatch.nodes
  ⟨nodes.toArray, 12 * nodes.length + 6 * patches.length + 4⟩

theorem assembleCavities_steps (patches : List (CavityPatch α)) (degree : ℕ)
    (hDegree : ∀ p ∈ patches, p.triangles.length ≤ degree) :
    (assembleCavities patches).steps ≤ patches.length * (12 * degree + 6) + 4 := by
  have hLengths (xs : List (CavityPatch α)) (h : ∀ p ∈ xs, p.triangles.length ≤ degree) :
      (xs.flatMap CavityPatch.nodes).length ≤ xs.length * degree := by
    induction xs with
    | nil => simp
    | cons p rest ih =>
      have hHead := h p List.mem_cons_self
      have hTail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.flatMap_cons, List.length_append, CavityPatch.nodes, List.length_map,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hCost := Nat.mul_le_mul_left 12 (hLengths patches hDegree)
  change 12 * (patches.flatMap CavityPatch.nodes).length + 6 * patches.length + 4 ≤ _
  rw [Nat.mul_add, Nat.mul_left_comm patches.length 12]
  omega

theorem assembleCavities_retiling (fine : Array (Node α)) (patches : List (CavityPatch α))
    (hValid : ∀ p ∈ patches, p.Valid fine)
    (hChildren : patches.Pairwise fun p q => Disjoint p.children.toFinset q.children.toFinset)
    (hCover : ∀ j < fine.size, ∃ p ∈ patches, j ∈ p.children) : Retiling (assembleCavities patches).out fine := by
  classical
  let nodes := patches.flatMap CavityPatch.nodes
  let coarse := (assembleCavities patches).out
  have hFromNodes {a : Node α} {i : ℕ} (hi : coarse[i]? = some a) :
      ∃ (p : CavityPatch α) (t : Triangle), p ∈ patches ∧ t ∈ p.triangles ∧ a = ⟨t, p.label, p.children⟩ := by
    have hi' : nodes[i]? = some a := by simpa [coarse, assembleCavities, nodes] using hi
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hi')
    obtain ⟨t, ht, hOut⟩ := List.mem_map.mp ha
    exact ⟨p, t, hp, ht, hOut.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a hi x hx
    obtain ⟨p, t, hp, ht, rfl⟩ := hFromNodes hi
    have hNew : x ∈ triangleRegion p.triangles := mem_triangleRegion.mpr ⟨t, ht, hx⟩
    rwa [(hValid p hp).region] at hNew
  · intro j a hj x hx
    have hjRange : j < fine.size := (Array.getElem?_eq_some_iff.mp hj).1
    obtain ⟨p, hp, hChild⟩ := hCover j hjRange
    have hRegion : x ∈ p.oldRegion fine := ⟨j, hChild, a, hj, hx⟩
    rw [← (hValid p hp).region] at hRegion
    obtain ⟨t, ht, hxT⟩ := mem_triangleRegion.mp hRegion
    let b : Node α := ⟨t, p.label, p.children⟩
    have hMem : b ∈ nodes := List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hMem
    exact ⟨i, b, by simpa [coarse, assembleCavities, nodes] using hi, hxT⟩
  · intro i j a hi hj
    obtain ⟨p, t, hp, _, rfl⟩ := hFromNodes hi
    exact (hValid p hp).inRange _ hj
  · intro i k j a b hi hk hja hjb hOverlap
    have hPair := List.pairwise_iff_getElem.mp (cavity_nodes_pairwise fine patches hValid hChildren)
    have hia : nodes[i]? = some a := by simpa [coarse, assembleCavities, nodes] using hi
    have hkb : nodes[k]? = some b := by simpa [coarse, assembleCavities, nodes] using hk
    obtain ⟨hiLen, hia⟩ := List.getElem?_eq_some_iff.mp hia
    obtain ⟨hkLen, hkb⟩ := List.getElem?_eq_some_iff.mp hkb
    rcases lt_trichotomy i k with h | rfl | h
    · have hSep := hPair i k hiLen hkLen h
      rw [hia, hkb] at hSep
      obtain ⟨q, hqA, hqB⟩ := hOverlap
      exact (Set.disjoint_left.mp (hSep j hja hjb) hqA hqB).elim
    · rfl
    · have hSep := hPair k i hkLen hiLen h
      rw [hia, hkb] at hSep
      obtain ⟨q, hqA, hqB⟩ := hOverlap
      exact (Set.disjoint_left.mp (hSep j hjb hja) hqB hqA).elim

end ConvexLean.AreaPointLocation
