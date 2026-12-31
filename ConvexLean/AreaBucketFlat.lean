import ConvexLean.AreaCoplanarClassify

/-! The measured planar branch for support buckets. Small buckets are
scanned, and a nonplanar classification carries the exact obstruction. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaEnvelope (LiftPlane value classifyPlane classifyPlane_verified)
open Cost (Counted)

private def scanWrites (q : Point) : List Write → Counted (Option Write)
  | [] => ⟨none, 4⟩
  | w :: ws =>
    let tail := scanWrites q ws
    let best := match tail.out with
      | none => w
      | some next => if value q w.lift ≤ value q next.lift then next else w
    ⟨some best, tail.steps + 16⟩

private theorem scanWrites_correct (q : Point) (ws : List Write) :
    Best q (fun w => w ∈ ws) (scanWrites q ws).out := by
  induction ws with
  | nil => simp [scanWrites, Best]
  | cons w ws ih =>
    cases h : (scanWrites q ws).out with
    | none =>
      rw [h] at ih
      simp only [scanWrites, h, Best]
      refine ⟨List.mem_cons_self, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_rfl
      · exact (ih u hu).elim
    | some best =>
      rw [h] at ih
      by_cases he : value q w.lift ≤ value q best.lift
      · simp only [scanWrites, h, ite_eq_left he, Best]
        refine ⟨List.mem_cons_of_mem _ ih.1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact he
        · exact ih.2 u hu
      · simp only [scanWrites, h, ite_eq_right he, Best]
        refine ⟨List.mem_cons_self, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le_rfl
        · exact (ih.2 u hu).trans (le_of_not_ge he)

private theorem scanWrites_steps (q : Point) (ws : List Write) : (scanWrites q ws).steps = 16 * ws.length + 4 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [scanWrites, ih, List.length_cons, Nat.mul_succ]

private def shortBucket (ws : List Write) (hSmall : ws.length ≤ 2) : CoplanarWriteQueries ws where
  query q := scanWrites q ws
  correct := fun q => scanWrites_correct q ws
  steps := fun q => by rw [scanWrites_steps]; omega

inductive FlatBucket (ws : List Write) where
  | support : CoplanarWriteQueries ws → FlatBucket ws
  | spatial : (¬ ∃ plane : LiftPlane, ∀ w ∈ ws, plane.Contains w.lift) → FlatBucket ws

private def prepareFlatBucketWithBound (ws : List Write) (hKeys : (ws.map (fun w => w.lift.1.2)).Nodup)
    (hTurn : ∀ a b c tail, ws = a :: b :: c :: tail → orient a.lift.1 b.lift.1 c.lift.1 ≠ 0) :
    {out : Counted (FlatBucket ws) // out.steps ≤ 1160 * ((ws.length + 1) * (ws.length.log2 + 2)) + 68} := by
  match ws with
  | [] => exact ⟨⟨.support (shortBucket [] (by decide)), 8⟩, by simp⟩
  | [a] => exact ⟨⟨.support (shortBucket [a] (by simp)), 8⟩, by simp⟩
  | [a,b] => exact ⟨⟨.support (shortBucket [a,b] (by simp)), 8⟩, by simp⟩
  | a :: b :: c :: tail =>
    let rows := a :: b :: c :: tail
    let bound := (rows.length + 1) * (rows.length.log2 + 2)
    let chosen := classifyPlane a.lift b.lift c.lift (tail.map Write.lift)
    have hCert := classifyPlane_verified a.lift b.lift c.lift (tail.map Write.lift) (hTurn a b c tail rfl)
    have h := hCert.1
    have hChosen : chosen.steps ≤ 32 * tail.length + 44 := by simpa only [chosen, List.length_map] using hCert.2
    have hLen : tail.length ≤ bound :=
      (by dsimp [rows]; omega : tail.length ≤ rows.length + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    change (match chosen.out with
      | none => ¬ ∃ plane : LiftPlane, ∀ z ∈ (a :: b :: c :: tail).map Write.lift, plane.Contains z
      | some plane => ∀ z ∈ (a :: b :: c :: tail).map Write.lift, plane.Contains z) at h
    cases hp : chosen.out with
    | none =>
      refine ⟨⟨.spatial ?_, chosen.steps + 8⟩, ?_⟩
      · rw [hp] at h
        rintro ⟨plane, hPlane⟩
        exact h ⟨plane, fun z hz => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact hPlane w hw⟩
      · change chosen.steps + 8 ≤ 1160 * bound + 68
        omega
    | some plane =>
      rw [hp] at h
      have hPlane (w : Write) (hw : w ∈ rows) : plane.Contains w.lift :=
        h _ (List.mem_map_of_mem hw)
      let built := prepareCoplanarWrites rows hKeys plane hPlane
      have hBuilt : built.steps ≤ 1128 * bound + 16 := prepareCoplanarWrites_steps rows hKeys plane hPlane
      refine ⟨⟨.support built.out, chosen.steps + built.steps + 8⟩, ?_⟩
      change chosen.steps + built.steps + 8 ≤ 1160 * bound + 68
      omega

def prepareFlatBucket (ws : List Write) (hKeys : (ws.map (fun w => w.lift.1.2)).Nodup)
    (hTurn : ∀ a b c tail, ws = a :: b :: c :: tail → orient a.lift.1 b.lift.1 c.lift.1 ≠ 0) :
    Counted (FlatBucket ws) :=
  (prepareFlatBucketWithBound ws hKeys hTurn).val

theorem prepareFlatBucket_steps (ws : List Write) (hKeys : (ws.map (fun w => w.lift.1.2)).Nodup)
    (hTurn : ∀ a b c tail, ws = a :: b :: c :: tail → orient a.lift.1 b.lift.1 c.lift.1 ≠ 0) :
    (prepareFlatBucket ws hKeys hTurn).steps ≤ 1160 * ((ws.length + 1) * (ws.length.log2 + 2)) + 68 :=
  (prepareFlatBucketWithBound ws hKeys hTurn).property

end ConvexLean.AreaBuckets
