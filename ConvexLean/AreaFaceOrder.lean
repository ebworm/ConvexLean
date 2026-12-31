import ConvexLean.AreaFaceWalk
import ConvexLean.RayMerge

/-! Recover increasing coordinate order by merging the two ascending paths
from the minimum of a tied face. Each active vertex is in one of the paths. -/

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

private def walkFromContact {n : Nat} (neighbors : Fin n → List (Fin n)) :
    Option (Fin n) → Counted (List (Fin n))
  | none => ⟨[], 4⟩
  | some v => walkFaceAscending neighbors n v

def orderTiedFace {n : Nat} (neighbors : Fin n → List (Fin n)) (minimum : Fin n) : Counted (List (Fin n)) :=
  let first := walkFromContact neighbors (neighbors minimum).head?
  let second := walkFromContact neighbors (neighbors minimum)[1]?
  let merged := RayMerge.merge first.out second.out
  ⟨minimum :: merged.out, first.steps + second.steps + merged.steps + 16⟩

private theorem twoContact_slots {V : Type*} (row : List V) (hSize : row.length ≤ 2) {v : V} (hv : v ∈ row) :
    row.head? = some v ∨ row[1]? = some v := by
  cases row with
  | nil => simp at hv
  | cons a tail =>
    cases tail with
    | nil => exact Or.inl (by simp [(List.mem_singleton.mp hv).symm])
    | cons b rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hSize; omega)
      subst rest
      rcases List.mem_cons.mp hv with he | hb
      · exact Or.inl (by simp [he])
      · exact Or.inr (by simp [List.mem_singleton.mp hb])

private theorem walkFromContact_verified {n : Nat} (neighbors : Fin n → List (Fin n)) (face : Finset (Fin n))
    (hRows : ∀ a ∈ face, ∀ b ∈ neighbors a, b ∈ face) (hDegree : ∀ a ∈ face, (neighbors a).length ≤ 2)
    (minimum : Fin n) (hUnique : ∀ a ∈ face, minimum < a → ∀ b c,
      AscendingFaceEdge neighbors a b → AscendingFaceEdge neighbors a c → b = c)
    (root : Option (Fin n)) (hRoot : ∀ v, root = some v → v ∈ face ∧ minimum < v) :
    let walk := walkFromContact neighbors root
    walk.out.Pairwise (· < ·) ∧ (∀ v ∈ walk.out, v ∈ face) ∧
      (∀ v, v ∈ walk.out ↔ ∃ w, root = some w ∧ Relation.ReflTransGen (AscendingFaceEdge neighbors) w v) ∧
      walk.steps ≤ 32 * walk.out.length + 4 := by
  cases root with
  | none => simp [walkFromContact]
  | some v =>
    obtain ⟨hv, hvMin⟩ := hRoot v rfl
    obtain ⟨hSorted, hSite, hReach, hCost⟩ :=
      walkFaceAscending_verified neighbors face hRows hDegree minimum hUnique n v hv hvMin (Nat.le_add_right _ _)
    refine ⟨hSorted, hSite, ?_, hCost⟩
    intro w
    refine (hReach w).trans ⟨fun h => ⟨v, rfl, h⟩, ?_⟩
    rintro ⟨other, he, h⟩
    exact (Option.some.inj he).symm ▸ h

theorem orderTiedFace_verified {n : Nat} (neighbors : Fin n → List (Fin n)) (face : Finset (Fin n))
    (hRows : ∀ a ∈ face, ∀ b ∈ neighbors a, b ∈ face) (hDegree : ∀ a ∈ face, (neighbors a).length ≤ 2)
    (hNodup : ∀ a ∈ face, (neighbors a).Nodup)
    (hReverse : ∀ a ∈ face, ∀ b ∈ neighbors a, a ∈ neighbors b)
    (minimum : Fin n) (hMinMember : minimum ∈ face) (hMin : ∀ v ∈ face, minimum ≤ v)
    (hNoSelf : minimum ∉ neighbors minimum)
    (hSmaller : ∀ v ∈ face, v ≠ minimum → ∃ p ∈ neighbors v, p < v) :
    let result := orderTiedFace neighbors minimum
    result.out.Pairwise (· < ·) ∧ result.out.toFinset = face ∧ result.steps ≤ 96 * face.card + 28 := by
  have hFromMin : ∀ v ∈ face, Relation.ReflTransGen (AscendingFaceEdge neighbors) minimum v := by
    have hByRank (k : Nat) : ∀ v ∈ face, v.val = k → Relation.ReflTransGen (AscendingFaceEdge neighbors) minimum v := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro v hv hk
        by_cases he : v = minimum
        · exact he.symm ▸ Relation.ReflTransGen.refl
        · obtain ⟨p, hp, hLt⟩ := hSmaller v hv he
          have hValues : p.val < v.val := hLt
          have hPk : p.val < k := hValues.trans_eq hk
          exact (ih p.val hPk p (hRows v hv p hp) rfl).tail ⟨hReverse v hv p hp, hLt⟩
    exact fun v hv => hByRank v.val v hv rfl
  have hUnique : ∀ a ∈ face, minimum < a → ∀ b c,
      AscendingFaceEdge neighbors a b → AscendingFaceEdge neighbors a c → b = c := by
    intro a ha hMinA b c hb hc
    by_contra hNe
    obtain ⟨d, hd, hBelow⟩ := hSmaller a ha hMinA.ne'
    have hBig : 2 < (neighbors a).toFinset.card := Finset.two_lt_card.mpr
      ⟨d, List.mem_toFinset.mpr hd, b, List.mem_toFinset.mpr hb.1, c, List.mem_toFinset.mpr hc.1,
        (hBelow.trans hb.2).ne, (hBelow.trans hc.2).ne, hNe⟩
    rw [List.toFinset_card_of_nodup (hNodup a ha)] at hBig
    exact hBig.not_ge (hDegree a ha)
  have hRoot (v : Fin n) (hv : v ∈ neighbors minimum) : v ∈ face ∧ minimum < v := by
    have hSite := hRows minimum hMinMember v hv
    exact ⟨hSite, lt_of_le_of_ne (hMin v hSite) (fun he => hNoSelf (he.symm ▸ hv))⟩
  let first := walkFromContact neighbors (neighbors minimum).head?
  let second := walkFromContact neighbors (neighbors minimum)[1]?
  obtain ⟨hFirst, hFirstSites, hFirstReach, hFirstTime⟩ :=
    walkFromContact_verified neighbors face hRows hDegree minimum hUnique (neighbors minimum).head?
      (fun v hv => hRoot v (List.mem_of_head? hv))
  obtain ⟨hSecond, hSecondSites, hSecondReach, hSecondTime⟩ :=
    walkFromContact_verified neighbors face hRows hDegree minimum hUnique (neighbors minimum)[1]?
      (fun v hv => hRoot v (List.mem_of_getElem? hv))
  change first.out.Pairwise (· < ·) at hFirst
  change second.out.Pairwise (· < ·) at hSecond
  let merged := RayMerge.merge first.out second.out
  obtain ⟨hSorted, hSet, hCost⟩ := RayMerge.merge_spec first.out second.out hFirst hSecond
  have hUnion (v : Fin n) : v ∈ merged.out ↔ v ∈ first.out ∨ v ∈ second.out := by
    change v ∈ (RayMerge.merge first.out second.out).out ↔ _
    rw [← List.mem_toFinset, hSet, Finset.mem_union]
    simp only [List.mem_toFinset]
  have hFirstAfter (v : Fin n) (hv : v ∈ first.out) : minimum < v := by
    obtain ⟨w, hw, hPath⟩ := (hFirstReach v).mp hv
    exact (hRoot w (List.mem_of_head? hw)).2.trans_le (ascendingFaceEdge_le neighbors hPath)
  have hSecondAfter (v : Fin n) (hv : v ∈ second.out) : minimum < v := by
    obtain ⟨w, hw, hPath⟩ := (hSecondReach v).mp hv
    exact (hRoot w (List.mem_of_getElem? hw)).2.trans_le (ascendingFaceEdge_le neighbors hPath)
  have hCoverage : (minimum :: merged.out).toFinset = face := by
    ext v
    simp only [List.mem_toFinset, List.mem_cons, hUnion]
    constructor
    · rintro (he | h | h)
      · exact he.symm ▸ hMinMember
      · exact hFirstSites v h
      · exact hSecondSites v h
    · intro h
      rcases (hFromMin v h).cases_head with he | ⟨w, hw, hPath⟩
      · exact Or.inl he.symm
      · rcases twoContact_slots (neighbors minimum) (hDegree minimum hMinMember) hw.1 with hSlot | hSlot
        · exact Or.inr (Or.inl ((hFirstReach v).mpr ⟨w, hSlot, hPath⟩))
        · exact Or.inr (Or.inr ((hSecondReach v).mpr ⟨w, hSlot, hPath⟩))
  have hLenA : first.out.length ≤ face.card := by
    rw [← List.toFinset_card_of_nodup (hFirst.imp (fun h => h.ne))]
    exact Finset.card_le_card (fun v hv => hFirstSites v (List.mem_toFinset.mp hv))
  have hLenB : second.out.length ≤ face.card := by
    rw [← List.toFinset_card_of_nodup (hSecond.imp (fun h => h.ne))]
    exact Finset.card_le_card (fun v hv => hSecondSites v (List.mem_toFinset.mp hv))
  change (minimum :: merged.out).Pairwise (· < ·) ∧ (minimum :: merged.out).toFinset = face ∧
    first.steps + second.steps + merged.steps + 16 ≤ _
  refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ((hUnion v).mp hv).elim (hFirstAfter v) (hSecondAfter v), hSorted⟩,
    hCoverage, ?_⟩
  change first.steps ≤ 32 * first.out.length + 4 at hFirstTime
  change second.steps ≤ 32 * second.out.length + 4 at hSecondTime
  change merged.steps ≤ 16 * (first.out.length + second.out.length) + 4 at hCost
  omega

end ConvexLean.AreaEnvelope
