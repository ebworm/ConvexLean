import ConvexLean.AreaUpperBoundedCapTape

/-! Retained requests give the next closed child directory its cap
tape, with one marker per finite stored cap or endpoint hint. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical BigOperators

private def upperAllowedOwnerCaps {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) : List (UpperMergeMarker n) :=
  let pieces := (rows.getD i.val (emptyBoundaryCursor _)).remaining
  (pieces.filterMap BoundaryPiece.endsAt ++ (pieces.head?.bind upperCapRootHint).toList ++
    (pieces.getLast?.bind upperCapRootHint).toList).map (fun y => ⟨y, .childCap i⟩)

private theorem upperAllowedOwnerCaps_length {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (i : Fin n) :
    (upperAllowedOwnerCaps rows i).length ≤ (rows.getD i.val (emptyBoundaryCursor _)).remaining.length + 2 := by
  let pieces := (rows.getD i.val (emptyBoundaryCursor _)).remaining
  have hEnds := List.length_filterMap_le BoundaryPiece.endsAt pieces
  have hFirst : (pieces.head?.bind upperCapRootHint).toList.length ≤ 1 := by
    cases pieces.head?.bind upperCapRootHint <;> simp
  have hLast : (pieces.getLast?.bind upperCapRootHint).toList.length ≤ 1 := by
    cases pieces.getLast?.bind upperCapRootHint <;> simp
  change ((pieces.filterMap BoundaryPiece.endsAt ++ (pieces.head?.bind upperCapRootHint).toList ++
    (pieces.getLast?.bind upperCapRootHint).toList).map (fun y => (⟨y, .childCap i⟩ : UpperMergeMarker n))).length ≤ pieces.length + 2
  simp only [List.length_map, List.length_append]
  omega

theorem prepareBoundedUpperCapTape_active_length {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n)
    (tape : List (UpperMergeMarker n)) (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hNone : ∀ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).previous = none)
    (hOrder : ∀ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore)
    (hCaps : ∀ i : Fin n, ∀ before p after, (rows.getD i.val (emptyBoundaryCursor _)).remaining = before ++ p :: after →
      ∀ q ∈ before, ∃ z, q.endsAt = some z) (block : Finset (Fin n))
    (hOwned : ∀ m ∈ (prepareBoundedUpperCapTape rows tape).out, ∃ i ∈ block, m.job = .childCap i) :
    (prepareBoundedUpperCapTape rows tape).out.length ≤
      (∑ i ∈ block, (rows.getD i.val (emptyBoundaryCursor _)).remaining.length) + 2 * block.card := by
  let hints := (prepareUpperCapHints rows.toList).out.toArray
  let result := prepareBoundedUpperCapTape rows tape
  obtain ⟨_, hNodup, _, hMem, _⟩ := prepareBoundedUpperCapTape_verified rows hRows tape hSorted
  let all := block.biUnion fun i => (upperAllowedOwnerCaps rows i).toFinset
  have hAllowed : result.out.toFinset ⊆ all := by
    intro marker hm
    have hIn := List.mem_toFinset.mp hm
    obtain ⟨i, hBlock, hi⟩ := hOwned marker hIn
    have he : marker = ⟨marker.ordinate, .childCap i⟩ := by cases marker; simp_all
    let y := marker.ordinate
    have hIs : (⟨y, .childCap i⟩ : UpperMergeMarker n) ∈ result.out := he ▸ hIn
    have hMatch := ((hMem i y).mp hIs).2
    have hElig := (upperCapFilterMatch_iff hints rows i y (hNone i) (hOrder i) (hCaps i)).mp hMatch
    rw [upperCapHints_lookup rows hRows i] at hElig
    have hiMem : (⟨y, .childCap i⟩ : UpperMergeMarker n) ∈ upperAllowedOwnerCaps rows i := by
      apply List.mem_map.mpr
      refine ⟨y, ?_, rfl⟩
      rcases hElig with ⟨p, hp, hend⟩ | hFirst | hLast
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨p, hp, hend⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr hFirst))
      · exact List.mem_append_right _ (Option.mem_toList.mpr hLast)
    exact Finset.mem_biUnion.mpr ⟨i, hBlock, List.mem_toFinset.mpr (he.symm ▸ hiMem)⟩
  rw [← List.toFinset_card_of_nodup hNodup]
  calc
    _ ≤ all.card := Finset.card_le_card hAllowed
    _ ≤ ∑ i ∈ block, (upperAllowedOwnerCaps rows i).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ block, ((rows.getD i.val (emptyBoundaryCursor _)).remaining.length + 2) :=
      Finset.sum_le_sum fun i _ => (List.toFinset_card_le _).trans (upperAllowedOwnerCaps_length rows i)
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

theorem prepareBoundedUpperCapTape_length {n : Nat} (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n)
    (tape : List (UpperMergeMarker n)) (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hNone : ∀ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).previous = none)
    (hOrder : ∀ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore)
    (hCaps : ∀ i : Fin n, ∀ before p after, (rows.getD i.val (emptyBoundaryCursor _)).remaining = before ++ p :: after →
      ∀ q ∈ before, ∃ z, q.endsAt = some z) :
    (prepareBoundedUpperCapTape rows tape).out.length ≤ indexedBoundaryWork n rows + 2 * n := by
  have hOwner := (prepareBoundedUpperCapTape_verified rows hRows tape hSorted).2.2.1
  have hActive := prepareBoundedUpperCapTape_active_length rows hRows tape hSorted hNone hOrder hCaps Finset.univ
    (fun m hm => by obtain ⟨i, hi⟩ := hOwner m hm; exact ⟨i, Finset.mem_univ _, hi⟩)
  simpa only [indexedBoundaryWork, Finset.card_univ, Fintype.card_fin] using hActive

theorem prepareBoundedUpperCapTape_isChildTape {n : Nat} (lift : Fin n → Lift) (block : Finset (Fin n))
    (rows : Array (BoundaryCursorData (Fin n))) (hRows : rows.size = n) (tape : List (UpperMergeMarker n))
    (hSorted : tape.Pairwise (fun a b => a.ordinate ≤ b.ordinate))
    (hNone : ∀ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).previous = none)
    (hOrder : ∀ i : Fin n, (rows.getD i.val (emptyBoundaryCursor _)).remaining.Pairwise BoundaryPiece.endsBefore)
    (hCaps : ∀ i : Fin n, ∀ before p after, (rows.getD i.val (emptyBoundaryCursor _)).remaining = before ++ p :: after →
      ∀ q ∈ before, ∃ z, q.endsAt = some z)
    (hInactive : ∀ i ∉ block, (rows.getD i.val (emptyBoundaryCursor _)).remaining = [])
    (hCapMention : ∀ i ∈ block, ∀ p ∈ (rows.getD i.val (emptyBoundaryCursor _)).remaining, ∀ y,
      p.endsAt = some y → ∃ m ∈ tape, m.ordinate = y ∧ m.job.mentions i)
    (hDomain : ∀ i ∈ block, ∀ y ∈ frontier (upperOrdinateDomain (lift '' (block : Set (Fin n))) (lift i)),
      (∃ m ∈ tape, m.ordinate = y ∧ m.job.mentions i) ∧
        let pieces := (rows.getD i.val (emptyBoundaryCursor _)).remaining
        pieces.head?.bind upperCapRootHint = some y ∨ pieces.getLast?.bind upperCapRootHint = some y) :
    UpperChildCapTape lift block rows (prepareBoundedUpperCapTape rows tape).out := by
  let hints := (prepareUpperCapHints rows.toList).out.toArray
  obtain ⟨hTape, _, hOwner, hMem, _⟩ := prepareBoundedUpperCapTape_verified rows hRows tape hSorted
  refine ⟨hTape, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, hi⟩ := hOwner m hm
    refine ⟨i, ?_, hi⟩
    by_contra hNot
    let y := m.ordinate
    have he : m = ⟨y, .childCap i⟩ := by cases m; simp_all [y]
    have hHit := ((hMem i y).mp (he ▸ hm)).2
    have hElig := (upperCapFilterMatch_iff hints rows i y (hNone i) (hOrder i) (hCaps i)).mp hHit
    rw [upperCapHints_lookup rows hRows i] at hElig
    rw [hInactive i hNot] at hElig
    simp at hElig
  · intro i hi p hp y hy
    apply (hMem i y).mpr
    exact ⟨hCapMention i hi p hp y hy,
      (upperCapFilterMatch_iff hints rows i y (hNone i) (hOrder i) (hCaps i)).mpr (Or.inl ⟨p, hp, hy⟩)⟩
  · intro i hi y hy
    obtain ⟨hMark, hHints⟩ := hDomain i hi y hy
    apply (hMem i y).mpr
    refine ⟨hMark, (upperCapFilterMatch_iff hints rows i y (hNone i) (hOrder i) (hCaps i)).mpr (Or.inr ?_)⟩
    rwa [upperCapHints_lookup rows hRows i]

end ConvexLean.AreaEnvelope
