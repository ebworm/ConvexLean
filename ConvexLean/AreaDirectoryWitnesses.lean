import ConvexLean.AreaBoundaryWitnessSearch
import ConvexLean.AreaClosedBoundaryStep
import ConvexLean.AreaMergedWitnesses

/-! Produce one strict-support witness for every retained site of a certified directory. -/
namespace ConvexLean.AreaEnvelope

open AreaBuckets (StrictSupport)
open Cost (Counted)
open scoped Classical BigOperators

noncomputable section

def rowWitness {n : ℕ} (rows : Array (BoundaryCursorData (Fin n))) (site : Fin n) : Counted (Option Point) :=
  searchStrictBoundary none (rows.getD site.val (emptyBoundaryCursor _)).remaining

theorem rowWitness_correct {n : ℕ} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (rows : Array (BoundaryCursorData (Fin n))) (directory : ClosedUpperBoundaryDirectory lift Finset.univ rows)
    (site : Fin n) :
    (∀ q, (rowWitness rows site).out = some q → StrictSupport (Set.range lift) (lift site) q) ∧
      ((∃ q, StrictSupport (Set.range lift) (lift site) q) → (rowWitness rows site).out.isSome = true) := by
  have hRange : lift '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) = Set.range lift := by simp
  have hLift : Function.Injective lift := fun _ _ he => hX.injective (congrArg (fun z : Lift => z.1.1) he)
  have hSlope : Set.InjOn (fun z : Lift => z.1.1) (Set.range lift) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
    exact congrArg lift (hX.injective he)
  constructor
  · intro q hq
    obtain ⟨_, piece, hHead, hStrict⟩ := searchStrictBoundary_sound none _
      (directory.order site (Finset.mem_univ _)) (by simp) hq
    have hCursor : (boundaryCursorAt rows q.2 site).remaining.head? = some piece := by
      unfold boundaryCursorAt
      rw [(advanceBoundaryWithPrevious_remaining _ _ _).1]
      exact hHead
    have hSlice := directory.closed site (Finset.mem_univ _) q.2 piece hCursor q.2 le_rfl hStrict.1
    rw [hRange] at hSlice
    exact hSlice.strictSupport_of_allows lift hSlope ⟨site, rfl⟩ hStrict
  · rintro ⟨q, hStrict⟩
    obtain ⟨p, hHead, hSlice⟩ := directory.cover site (Finset.mem_univ _) q.2 q.1 (by
      rw [hRange]
      intro w hw
      by_cases he : w = lift site
      · rw [he]
      · exact (hStrict w hw he).le)
    rw [hRange] at hSlice
    have hAllow := hSlice.strictAllows_of_support lift hLift hStrict
    exact searchStrictBoundary_complete none _ (by simp [atOrAfterOrdinate]) hHead hAllow

private def scanDirectoryWitnesses {n : ℕ} (rows : Array (BoundaryCursorData (Fin n))) :
    List (Fin n) → Counted (List (UpperHullWitness n))
  | [] => ⟨[], 4⟩
  | site :: tail =>
    let here := rowWitness rows site
    let rest := scanDirectoryWitnesses rows tail
    let result := match here.out with
      | none => rest.out
      | some q => ⟨site, q⟩ :: rest.out
    ⟨result, here.steps + rest.steps + 12⟩

private theorem scanDirectoryWitnesses_mem {n : ℕ} (rows : Array (BoundaryCursorData (Fin n))) (sites : List (Fin n))
    (w : UpperHullWitness n) : w ∈ (scanDirectoryWitnesses rows sites).out ↔
      w.site ∈ sites ∧ (rowWitness rows w.site).out = some w.query := by
  induction sites with
  | nil => simp [scanDirectoryWitnesses]
  | cons i tail ih =>
    cases h : (rowWitness rows i).out with
    | none =>
      simp only [scanDirectoryWitnesses, h, List.mem_cons, ih]
      constructor
      · exact fun ht => ⟨Or.inr ht.1, ht.2⟩
      · rintro ⟨he | ht, hw⟩
        · rw [he, h] at hw
          cases hw
        · exact ⟨ht, hw⟩
    | some q =>
      simp only [scanDirectoryWitnesses, h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ht)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr ht.1, ht.2⟩
      · rintro ⟨he | ht, hw⟩
        · left
          obtain ⟨u, p⟩ := w
          change u = i at he
          subst u
          change (rowWitness rows i).out = some p at hw
          rw [h] at hw
          rw [Option.some.inj hw]
        · exact Or.inr ⟨ht, hw⟩

private theorem scanDirectoryWitnesses_unique {n : ℕ} (rows : Array (BoundaryCursorData (Fin n)))
    (sites : List (Fin n)) (hSites : sites.Nodup) :
    ((scanDirectoryWitnesses rows sites).out.map UpperHullWitness.site).Nodup := by
  induction sites with
  | nil => simp [scanDirectoryWitnesses]
  | cons site tail ih =>
    cases h : (rowWitness rows site).out with
    | none => simpa [scanDirectoryWitnesses, h] using ih hSites.of_cons
    | some q =>
      simp only [scanDirectoryWitnesses, h, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hSites.of_cons⟩
      intro hMem
      obtain ⟨w, hw, he⟩ := List.mem_map.mp hMem
      exact (List.nodup_cons.mp hSites).1 (he ▸ ((scanDirectoryWitnesses_mem rows tail w).mp hw).1)

def prepareDirectoryWitnesses {n : ℕ} (rows : Array (BoundaryCursorData (Fin n))) : Counted (List (UpperHullWitness n)) :=
  let scan := scanDirectoryWitnesses rows (List.finRange n)
  ⟨scan.out, scan.steps + 8 * n + 4⟩

theorem prepareDirectoryWitnesses_steps {n : ℕ} (rows : Array (BoundaryCursorData (Fin n))) :
    (prepareDirectoryWitnesses rows).steps ≤ 96 * indexedBoundaryWork n rows + 24 * n + 8 := by
  let len (i : Fin n) := (rows.getD i.val (emptyBoundaryCursor _)).remaining.length
  have hScan (sites : List (Fin n)) :
      (scanDirectoryWitnesses rows sites).steps ≤ 96 * (sites.map len).sum + 16 * sites.length + 4 := by
    induction sites with
    | nil => simp [scanDirectoryWitnesses]
    | cons i tail ih =>
      have hI : (rowWitness rows i).steps ≤ 96 * len i + 4 := searchStrictBoundary_steps _ _
      change (rowWitness rows i).steps + (scanDirectoryWitnesses rows tail).steps + 12 ≤ _
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.mul_add]
      omega
  have hMass : ((List.finRange n).map len).sum = indexedBoundaryWork n rows := by
    have hAll : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [← List.sum_toFinset _ (List.nodup_finRange n), hAll]
    rfl
  have h := hScan (List.finRange n)
  rw [hMass, List.length_finRange] at h
  change (scanDirectoryWitnesses rows (List.finRange n)).steps + 8 * n + 4 ≤ _
  omega

theorem prepareDirectoryWitnesses_verified {n : ℕ} (lift : Fin n → Lift) (hX : StrictMono fun i => (lift i).1.1)
    (rows : Array (BoundaryCursorData (Fin n))) (directory : ClosedUpperBoundaryDirectory lift Finset.univ rows) :
    let witnesses := (prepareDirectoryWitnesses rows).out
    (witnesses.map UpperHullWitness.site).Nodup ∧
      (∀ w ∈ witnesses, StrictSupport (Set.range lift) (lift w.site) w.query) ∧
      ∀ i, (∃ q, StrictSupport (Set.range lift) (lift i) q) → ∃ w ∈ witnesses, w.site = i := by
  refine ⟨scanDirectoryWitnesses_unique rows _ (List.nodup_finRange n), ?_, ?_⟩
  · intro w hw
    exact (rowWitness_correct lift hX rows directory w.site).1 w.query
      ((scanDirectoryWitnesses_mem rows (List.finRange n) w).mp hw).2
  · intro i hi
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((rowWitness_correct lift hX rows directory i).2 hi)
    exact ⟨⟨i, q⟩, (scanDirectoryWitnesses_mem rows (List.finRange n) _).mpr ⟨List.mem_finRange _, hq⟩, rfl⟩

end
end ConvexLean.AreaEnvelope
