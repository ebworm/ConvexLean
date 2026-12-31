import ConvexLean.VisibilityIndexedReporter

/-! Find the incoming triangle of every directed boundary side in one
pass over the raw triangle records. -/
namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)
open FunnelTraversal

variable {n faces : ℕ} {P : Input n} {R : Set Point}

private def storeBoundaryEntries (next : Vector (Fin n) n) : List (EdgeOccurrence n faces) →
    Vector (Option (Entry faces)) n → Counted (Vector (Option (Entry faces)) n)
  | [], table => ⟨table, 4⟩
  | edge :: rest, table =>
    let table' := if next.get edge.first = edge.second then table.set edge.first.val (some edge.entry) else table
    let output := storeBoundaryEntries next rest table'
    ⟨output.out, output.steps + 20⟩

private theorem storeBoundaryEntries_steps (next : Vector (Fin n) n) (edges : List (EdgeOccurrence n faces))
    (table : Vector (Option (Entry faces)) n) : (storeBoundaryEntries next edges table).steps = 20 * edges.length + 4 := by
  induction edges generalizing table with
  | nil => rfl
  | cons edge rest ih => simp only [storeBoundaryEntries, ih, List.length_cons, Nat.mul_succ]

private theorem storeBoundaryEntries_out (next : Vector (Fin n) n) (edges : List (EdgeOccurrence n faces))
    (table : Vector (Option (Entry faces)) n) (root : Fin n) :
    let found := (storeBoundaryEntries next edges table).out.get root
    (∀ entry, found = some entry → table.get root = some entry ∨
      ∃ edge ∈ edges, edge.first = root ∧ edge.second = next.get root ∧ edge.entry = entry) ∧
      ((table.get root).isSome ∨ (∃ edge ∈ edges, edge.first = root ∧ edge.second = next.get root) → found.isSome) := by
  induction edges generalizing table with
  | nil => simp [storeBoundaryEntries]
  | cons edge rest ih =>
    by_cases hRoot : edge.first = root
    · by_cases hEdge : next.get edge.first = edge.second
      · have hMatch : next.get root = edge.second := (congrArg next.get hRoot).symm.trans hEdge
        simp only [storeBoundaryEntries, hRoot, ite_eq_left hMatch]
        let updated := table.set root.val (some edge.entry) root.isLt
        have hSet : updated.get root = some edge.entry := by
          change (table.set root.val (some edge.entry) root.isLt)[root.val] = _
          rw [Vector.getElem_set_self]
        obtain ⟨hOrigin, hPresent⟩ := ih updated
        refine ⟨?_, fun _ => hPresent (Or.inl (by simp [hSet]))⟩
        intro entry hEntry
        rcases hOrigin entry hEntry with hOld | ⟨e, he, hFirst, hSecond, hMatch⟩
        · exact Or.inr ⟨edge, List.mem_cons_self, hRoot, hEdge.symm.trans (congrArg next.get hRoot), Option.some.inj (hSet.symm.trans hOld)⟩
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hFirst, hSecond, hMatch⟩
      · simp only [storeBoundaryEntries, ite_eq_right hEdge]
        obtain ⟨hOrigin, hPresent⟩ := ih table
        refine ⟨?_, ?_⟩
        · intro entry he
          rcases hOrigin entry he with hOld | ⟨e, hm, hFirst, hSecond, hMatch⟩
          · exact Or.inl hOld
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ hm, hFirst, hSecond, hMatch⟩
        · intro hp
          apply hPresent
          rcases hp with hOld | ⟨e, he, hFirst, hSecond⟩
          · exact Or.inl hOld
          · rcases List.mem_cons.mp he with rfl | hRest
            · exact (hEdge ((congrArg next.get hFirst).trans hSecond.symm)).elim
            · exact Or.inr ⟨e, hRest, hFirst, hSecond⟩
    · let updated := if next.get edge.first = edge.second then table.set edge.first.val (some edge.entry) else table
      have hGet : updated.get root = table.get root := by
        dsimp only [updated]
        split
        · change (table.set edge.first.val (some edge.entry))[root.val] = table[root.val]
          rw [Vector.getElem_set_ne _ _ (fun he => hRoot (Fin.ext he))]
        · rfl
      obtain ⟨hOrigin, hPresent⟩ := ih updated
      refine ⟨?_, ?_⟩
      · intro entry he
        rcases hOrigin entry he with hOld | ⟨e, hm, hFirst, hSecond, hMatch⟩
        · exact Or.inl (hGet.symm.trans hOld)
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ hm, hFirst, hSecond, hMatch⟩
      · intro hp
        apply hPresent
        rcases hp with hOld | ⟨e, he, hFirst, hSecond⟩
        · exact Or.inl (hGet.symm ▸ hOld)
        · exact Or.inr ⟨e, (List.mem_cons.mp he).resolve_left (fun heq => hRoot (heq ▸ hFirst)), hFirst, hSecond⟩

def prepareBoundaryTreeEntries (triangles : RawTriangles n faces) (next : Vector (Fin n) n) :
    Counted (Vector (IndexedTreeEntry n faces) n) :=
  let occurrences := triangles.occurrences
  let stored := storeBoundaryEntries next occurrences.out (Vector.replicate n none)
  ⟨Vector.ofFn (fun root => ⟨next.get root, stored.out.get root⟩), occurrences.steps + stored.steps + 12 * n + 8⟩

theorem prepareBoundaryTreeEntries_verified (triangles : RawTriangles n faces) (next : Vector (Fin n) n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root) :
    let result := prepareBoundaryTreeEntries triangles next
    (∀ root, ∃ entry, result.out.get root = ⟨next.get root, some entry⟩ ∧
      (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root) ∧
    result.steps ≤ 108 * faces + 12 * n + 20 := by
  let stored := storeBoundaryEntries next triangles.occurrences.out (Vector.replicate n none)
  obtain ⟨hCount, hOccur⟩ := triangles.occurrences_verified
  refine ⟨?_, ?_⟩
  · intro root
    obtain ⟨entry, hFirst, hSecond⟩ := hExists root
    have hMem := (triangles.mem_occurrences _).mpr ⟨entry, rfl⟩
    obtain ⟨hOrigin, hPresent⟩ := storeBoundaryEntries_out next triangles.occurrences.out (Vector.replicate n none) root
    have hSome := hPresent (Or.inr ⟨triangles.occurrence entry, hMem, hFirst, hSecond⟩)
    obtain ⟨chosen, hChosen⟩ := Option.isSome_iff_exists.mp hSome
    rcases hOrigin chosen hChosen with hEmpty | ⟨edge, he, hRoot, hNeighbor, hEntry⟩
    · simp [Vector.get] at hEmpty
    · obtain ⟨e, rfl⟩ := (triangles.mem_occurrences edge).mp he
      change e = chosen at hEntry
      subst chosen
      refine ⟨e, ?_, hRoot, hNeighbor⟩
      change (Vector.ofFn (fun root => (⟨next.get root, stored.out.get root⟩ : IndexedTreeEntry n faces)))[root.val] = _
      rw [Vector.getElem_ofFn]
      change (⟨next.get root, stored.out.get root⟩ : IndexedTreeEntry n faces) = ⟨next.get root, some e⟩
      rw [hChosen]
  · have hCost := storeBoundaryEntries_steps next triangles.occurrences.out (Vector.replicate n none)
    change stored.steps = _ at hCost
    change triangles.occurrences.steps + stored.steps + 12 * n + 8 ≤ _
    omega

theorem prepareBoundaryTreeEntries_certified (triangles : RawTriangles n faces) (next : Vector (Fin n) n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root)
    (hGeometry : ∀ root entry, (triangles.occurrence entry).first = root → (triangles.occurrence entry).second = next.get root →
      IndexedTreeEntry.Certified P R triangles root ⟨next.get root, some entry⟩) :
    ∀ root, IndexedTreeEntry.Certified P R triangles root ((prepareBoundaryTreeEntries triangles next).out.get root) := by
  intro root
  obtain ⟨entry, hEntry, hFirst, hSecond⟩ := (prepareBoundaryTreeEntries_verified triangles next hExists).1 root
  rw [hEntry]
  exact hGeometry root entry hFirst hSecond

noncomputable def reportFromBoundaryTriangles [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hGP : Projection.GeneralPosition P)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees)
    (triangles : RawTriangles n faces) (next : Vector (Fin n) n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root)
    (hGeometry : ∀ root entry, (triangles.occurrence entry).first = root → (triangles.occurrence entry).second = next.get root →
      IndexedTreeEntry.Certified P R triangles root ⟨next.get root, some entry⟩) : Counted (FanPrepare.Reports P R) :=
  let starts := prepareBoundaryTreeEntries triangles next
  let reports := reportWithBoundaryTrees order hn trees hGP hNo triangles starts.out
    (prepareBoundaryTreeEntries_certified triangles next hExists hGeometry)
  ⟨reports.out, starts.steps + reports.steps + 4⟩

theorem reportFromBoundaryTriangles_verified [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hGP : Projection.GeneralPosition P)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) (hx : Function.Injective fun v => (P.pt v).1)
    (triangles : RawTriangles n faces) (next : Vector (Fin n) n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root)
    (hGeometry : ∀ root entry, (triangles.occurrence entry).first = root → (triangles.occurrence entry).second = next.get root →
      IndexedTreeEntry.Certified P R triangles root ⟨next.get root, some entry⟩) :
    let result := reportFromBoundaryTriangles order hn trees hGP hNo triangles next hExists hGeometry
    result.out.Complete ∧ result.out.edges.length = (visibleEdges P R).card ∧
      result.steps ≤ n * indexedTreeSteps n faces +
        (16 * (n.log2 + 1) + 124) * (n + 2 * (visibleEdges P R).card) + 316 * n + 108 * faces + 140 := by
  let starts := prepareBoundaryTreeEntries triangles next
  have hStarts := (prepareBoundaryTreeEntries_verified triangles next hExists).2
  let certified := prepareBoundaryTreeEntries_certified triangles next hExists hGeometry
  obtain ⟨hComplete, hCount, hReport⟩ := reportWithBoundaryTrees_verified order hn trees hGP hNo hx triangles starts.out certified
  refine ⟨hComplete, hCount, ?_⟩
  change starts.steps + (reportWithBoundaryTrees order hn trees hGP hNo triangles starts.out certified).steps + 4 ≤ _
  change starts.steps ≤ _ at hStarts
  change (reportWithBoundaryTrees order hn trees hGP hNo triangles starts.out certified).steps ≤ _ at hReport
  omega

theorem indexedTreeSteps_linear_log (hn : 0 < n) (hFaces : faces ≤ n) :
    indexedTreeSteps n faces ≤ 6000 * (n * (n.log2 + 2)) := by
  let L := n.log2 + 2
  have hL : 2 ≤ L := by simp [L]
  have hSize : max 1 (3 * faces) ≤ 3 * n := max_le (by omega) (Nat.mul_le_mul_left _ hFaces)
  have hPower : 3 * faces < 2 ^ (n.log2 + 3) := calc
    _ ≤ 4 * n := by omega
    _ < 4 * 2 ^ (n.log2 + 1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
    _ = _ := by
      conv_rhs => rw [show n.log2 + 3 = 2 + (n.log2 + 1) by omega, pow_add]
      rfl
  have hLog : (3 * faces).log2 + 2 ≤ 2 * L := by
    by_cases hf : 3 * faces = 0
    · simp [hf]; omega
    · have h := (Nat.log2_lt hf).mpr hPower
      unfold L
      omega
  have hBuild : 110 * ((3 * faces).log2 + 2) * max 1 (3 * faces) ≤ 660 * (n * L) := calc
    _ ≤ 110 * (2 * L) * (3 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left 110 hLog) hSize
    _ = _ := by ring
  have hFrames : (3776 * n.log2 + 3931) * faces ≤ 3776 * (n * L) := calc
    _ ≤ (3776 * L) * n := Nat.mul_le_mul (by unfold L; omega) hFaces
    _ = _ := by ring
  have hLin : n ≤ n * L := Nat.le_mul_of_pos_right _ (by omega)
  change _ ≤ 6000 * (n * L)
  unfold indexedTreeSteps
  omega

theorem reportFromBoundaryTriangles_rate [NeZero n] (order : Fin n ≃ Fin n) (hn : 1 < n)
    (trees : ∀ r : Fin n, RootPaths P R r) (hGP : Projection.GeneralPosition P)
    (hNo : BoundaryNoncrossing (BoundaryOrder.ofEnumeration order hn) trees) (hx : Function.Injective fun v => (P.pt v).1)
    (triangles : RawTriangles n faces) (next : Vector (Fin n) n) (hFaces : faces ≤ n)
    (hExists : ∀ root, ∃ entry, (triangles.occurrence entry).first = root ∧ (triangles.occurrence entry).second = next.get root)
    (hGeometry : ∀ root entry, (triangles.occurrence entry).first = root → (triangles.occurrence entry).second = next.get root →
      IndexedTreeEntry.Certified P R triangles root ⟨next.get root, some entry⟩) :
    (reportFromBoundaryTriangles order hn trees hGP hNo triangles next hExists hGeometry).steps ≤
      7000 * ((n ^ 2 + (visibleEdges P R).card) * (n.log2 + 2)) := by
  let m := (visibleEdges P R).card
  let L := n.log2 + 2
  have hSmall : n ≤ n ^ 2 * L := calc
    _ = n * 1 := by simp
    _ ≤ n * (n * L) := Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by unfold L; omega))
    _ = _ := by ring
  have hMass : n ≤ n ^ 2 := by calc
    _ = n * 1 := by simp
    _ ≤ n * n := Nat.mul_le_mul_left _ hn.le
    _ = _ := by ring
  have hTree : n * indexedTreeSteps n faces ≤ 6000 * (n ^ 2 * L) := calc
    _ ≤ n * (6000 * (n * L)) := Nat.mul_le_mul_left _ (indexedTreeSteps_linear_log (by omega) hFaces)
    _ = _ := by ring
  have hEvents : (16 * (n.log2 + 1) + 124) * (n + 2 * m) ≤ 124 * (n ^ 2 * L) + 248 * (m * L) := calc
    _ ≤ (124 * L) * (n ^ 2 + 2 * m) := Nat.mul_le_mul (by unfold L; omega) (Nat.add_le_add_right hMass _)
    _ = _ := by ring
  have hBound := (reportFromBoundaryTriangles_verified order hn trees hGP hNo hx triangles next hExists hGeometry).2.2
  change _ ≤ 7000 * ((n ^ 2 + m) * L)
  rw [Nat.add_mul, Nat.mul_add]
  change _ ≤ n * indexedTreeSteps n faces + (16 * (n.log2 + 1) + 124) * (n + 2 * m) + 316 * n + 108 * faces + 140 at hBound
  omega

end ConvexLean.PolygonVisibility.ParentJournal
