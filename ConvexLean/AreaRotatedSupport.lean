import ConvexLean.AreaBucketUpperInput
import ConvexLean.AreaUpperQuerySize

/-! Convert exact upper hull rows into a batched support program on the original records. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

structure UpperHullBuilder where
  build (ws : List Write) : ws ≠ [] → UpperBucketSites ws → Counted (UpperHullOutput ws)
  factor : ℕ
  steps (ws : List Write) (hNonempty : ws ≠ []) (good : UpperBucketSites ws) :
    (build ws hNonempty good).steps ≤ factor * (ws.length * (ws.length.log2 + 2))

private def rotateQuery (q : TaggedQuery) : TaggedQuery :=
  { q with query := { q.query with point := rotateBucketPoint q.query.point } }

private def unrotateQuery (q : TaggedQuery) : TaggedQuery :=
  { q with query := { q.query with point := unrotateBucketPoint q.query.point } }

private theorem unrotateQuery_rotate (q : TaggedQuery) : unrotateQuery (rotateQuery q) = q := by
  rcases q with ⟨id, time, lo, hi, point⟩
  simp [unrotateQuery, rotateQuery]

private def unrotateAnswer (a : Answer) : Answer := (unrotateQuery a.1, a.2.map unrotateBucketWrite)

private theorem rotatedBest (ws : List Write) (q : TaggedQuery) (choice : Option Write)
    (hBest : Best (rotateQuery q).query.point (fun w => w ∈ ws.map rotateBucketWrite) choice) :
    Best q.query.point (fun w => w ∈ ws) (choice.map unrotateBucketWrite) := by
  cases choice with
  | none =>
    intro w hw
    exact hBest (rotateBucketWrite w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
  | some z =>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hBest.1
    simp only [Option.map_some, unrotateBucketWrite_rotate, Best]
    refine ⟨hw, fun u hu => ?_⟩
    have hBound := hBest.2 (rotateBucketWrite u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    simpa only [rotateQuery, rotateBucketWrite_value] using hBound

def runRotatedSupport (builder : UpperHullBuilder) (ws : List Write) (qs : List TaggedQuery)
    (good : UpperBucketSites (ws.map rotateBucketWrite)) : Counted (List Answer) :=
  if hEmpty : ws = [] then ⟨qs.map fun q => (q, none), 4 * qs.length + 4⟩ else
    let sites := ws.map rotateBucketWrite
    let hull := builder.build sites (by simpa [sites] using hEmpty) good
    let located := runUpperQueryBatch hull.out (qs.map rotateQuery)
    ⟨located.out.map unrotateAnswer, hull.steps + located.steps + 10 * ws.length + 24 * qs.length + 8⟩

theorem runRotatedSupport_queryOrder (builder : UpperHullBuilder) (ws : List Write) (qs : List TaggedQuery)
    (good : UpperBucketSites (ws.map rotateBucketWrite)) :
    (runRotatedSupport builder ws qs good).out.map Prod.fst = qs := by
  by_cases hEmpty : ws = []
  · simp [runRotatedSupport, hEmpty, List.map_map, Function.comp_def]
  · simp only [runRotatedSupport, dite_eq_right hEmpty, List.map_map]
    rw [show Prod.fst ∘ unrotateAnswer = unrotateQuery ∘ Prod.fst from rfl, ← List.map_map,
      runUpperQueryBatch_queryOrder, List.map_map]
    simp [Function.comp_def, unrotateQuery_rotate]

theorem runRotatedSupport_correct (builder : UpperHullBuilder) (ws : List Write) (qs : List TaggedQuery)
    (good : UpperBucketSites (ws.map rotateBucketWrite)) (a : Answer)
    (ha : a ∈ (runRotatedSupport builder ws qs good).out) :
    Best a.1.query.point (fun w => w ∈ ws) a.2 := by
  by_cases hEmpty : ws = []
  · simp only [runRotatedSupport, dite_eq_left hEmpty] at ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    simp [hEmpty, Best]
  · let sites := ws.map rotateBucketWrite
    have hSites : sites ≠ [] := by simpa [sites] using hEmpty
    let hull := builder.build sites hSites good
    simp only [runRotatedSupport, dite_eq_right hEmpty] at ha
    obtain ⟨answer, hAnswer, rfl⟩ := List.mem_map.mp ha
    have hQuery := List.mem_map_of_mem (f := Prod.fst) hAnswer
    rw [runUpperQueryBatch_queryOrder] at hQuery
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hQuery
    have hBest := runUpperQueryBatch_correct hull.out hSites good.distinctSlope good.noncollinear _ _ hAnswer
    have hQ : (unrotateAnswer answer).1 = q := by
      change unrotateQuery answer.1 = q
      rw [← hq, unrotateQuery_rotate]
    change Best (unrotateAnswer answer).1.query.point (fun w => w ∈ ws) (answer.2.map unrotateBucketWrite)
    rw [hQ]
    exact rotatedBest ws q answer.2 (by simpa only [hq] using hBest)

private theorem rotatedLog2Mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a = 0
  · simp [hz]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero hz).trans_le h).ne').mpr ((Nat.log2_self_le hz).trans h)

theorem runRotatedSupport_site_steps (builder : UpperHullBuilder) (ws : List Write) (qs : List TaggedQuery)
    (good : UpperBucketSites (ws.map rotateBucketWrite)) :
    let m := ws.length + qs.length
    (runRotatedSupport builder ws qs good).steps ≤ (builder.factor + 500070) * (m * (ws.length.log2 + 2)) + 4 := by
  let a := ws.length
  let b := qs.length
  let m := a + b
  let L := a.log2 + 2
  have hCharge : a + b ≤ m * L := Nat.le_mul_of_pos_right _ (by unfold L; omega)
  change (runRotatedSupport builder ws qs good).steps ≤ (builder.factor + 500070) * (m * L) + 4
  by_cases hEmpty : ws = []
  · have ha : a = 0 := by simp [a, hEmpty]
    simp only [runRotatedSupport, dite_eq_left hEmpty, Nat.add_mul]
    change 4 * b + 4 ≤ _
    omega
  · let sites := ws.map rotateBucketWrite
    have hSites : sites ≠ [] := by simpa [sites] using hEmpty
    have ha : 0 < a := List.length_pos_iff.mpr hEmpty
    have hLen : sites.length = a := by simp [sites, a]
    let hull := builder.build sites hSites good
    obtain ⟨hRows, hDegrees⟩ := hull.out.size_bounds good.distinctX
    rw [hLen] at hRows hDegrees
    have hLoc := runUpperQueryBatch_steps hull.out hSites good.distinctSlope good.noncollinear
      (qs.map rotateQuery) a ha hRows (by omega)
    rw [List.length_map] at hLoc
    change (runUpperQueryBatch hull.out (qs.map rotateQuery)).steps ≤ 500000 * (m * L) + 66 at hLoc
    have hBuild := builder.steps sites hSites good
    change hull.steps ≤ _ at hBuild
    rw [hLen] at hBuild
    have haRate : a * L ≤ m * L := Nat.mul_le_mul_right L (Nat.le_add_right a b)
    have hBuild' := hBuild.trans (Nat.mul_le_mul_left builder.factor haRate)
    change hull.steps ≤ builder.factor * (m * L) at hBuild'
    have hAtLeast : 2 ≤ m * L := by
      exact (show 2 ≤ L by unfold L; omega).trans (Nat.le_mul_of_pos_left _ (show 0 < m by dsimp [m]; omega))
    simp only [runRotatedSupport, dite_eq_right hEmpty]
    change hull.steps + (runUpperQueryBatch hull.out (qs.map rotateQuery)).steps + 10 * a + 24 * b + 8 ≤ _
    rw [Nat.add_mul]
    omega

theorem runRotatedSupport_steps (builder : UpperHullBuilder) (ws : List Write) (qs : List TaggedQuery)
    (good : UpperBucketSites (ws.map rotateBucketWrite)) :
    let m := ws.length + qs.length
    (runRotatedSupport builder ws qs good).steps ≤ (builder.factor + 500070) * (m * (m.log2 + 2)) + 4 := by
  intro m
  have hLog := Nat.add_le_add_right (rotatedLog2Mono (Nat.le_add_right ws.length qs.length)) 2
  exact (runRotatedSupport_site_steps builder ws qs good).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLog)) _)

end
end ConvexLean.AreaBuckets
