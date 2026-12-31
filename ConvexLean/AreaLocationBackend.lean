import ConvexLean.AreaBatch

/-! Hull and subdivision point-location interfaces for the geometric
subroutines used by the area cut batches. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open Cost (Counted)
open AreaEnvelope (Lift ConeGenerated neighbors_suffice value)

def liftedSites (ws : List Write) : Set Lift := {z | ∃ w ∈ ws, w.lift = z}

structure LiftHull (ws : List Write) where
  vertices : List Write
  fromInput : ∀ w ∈ vertices, w ∈ ws
  incident : Write → Finset Lift
  incidentSites : ∀ w ∈ vertices, (incident w : Set Lift) ⊆ liftedSites ws
  cone : ∀ w ∈ vertices, ConeGenerated (liftedSites ws) w.lift (incident w)

structure SubdivisionLocator {ws : List Write} (hull : LiftHull ws) (qs : List TaggedQuery) where
  locate : TaggedQuery → Counted Write
  contains (q : TaggedQuery) : q ∈ qs →
    (locate q).out ∈ hull.vertices ∧ ∀ z ∈ hull.incident (locate q).out,
      value q.query.point z ≤ value q.query.point (locate q).out.lift

structure GeometricSupport where
  hull : ∀ ws : List Write, Counted (LiftHull ws)
  subdivision : ∀ {ws : List Write} (h : LiftHull ws) (qs : List TaggedQuery),
    ws ≠ [] → Counted (SubdivisionLocator h qs)
  hullFactor : Nat
  prepareFactor : Nat
  queryFactor : Nat
  hullSteps : ∀ ws, (hull ws).steps ≤ hullFactor * ws.length * (ws.length.log2 + 2)
  prepareSteps : ∀ {ws} (h : LiftHull ws) qs (hws : ws ≠ []),
    (subdivision h qs hws).steps ≤ prepareFactor * (ws.length + qs.length) * (ws.length.log2 + 2)
  querySteps : ∀ {ws} (h : LiftHull ws) qs (hws : ws ≠ []) q,
    ((subdivision h qs hws).out.locate q).steps ≤ queryFactor * (ws.length.log2 + 2)

private def askSubdivision (ask : TaggedQuery → Counted Write) : List TaggedQuery → Counted (List Answer)
  | [] => ⟨[], 4⟩
  | q :: qs =>
    let here := ask q
    let rest := askSubdivision ask qs
    ⟨(q, some here.out) :: rest.out, here.steps + rest.steps + 8⟩

private theorem askSubdivision_out (ask : TaggedQuery → Counted Write) (qs : List TaggedQuery) :
    (askSubdivision ask qs).out = qs.map (fun q => (q, some (ask q).out)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [askSubdivision, ih, List.map_cons]

private theorem askSubdivision_steps (ask : TaggedQuery → Counted Write) (qs : List TaggedQuery) (B : Nat)
    (hAsk : ∀ q, (ask q).steps ≤ B) : (askSubdivision ask qs).steps ≤ qs.length * (B + 8) + 4 := by
  induction qs with
  | nil => simp [askSubdivision]
  | cons q qs ih =>
    have h := hAsk q
    simp only [askSubdivision, List.length_cons]
    rw [Nat.succ_mul]
    omega

def GeometricSupport.run (B : GeometricSupport) (ws : List Write) (qs : List TaggedQuery) : Counted (List Answer) :=
  if hws : ws = [] then ⟨qs.map (fun q => (q, none)), 4 * qs.length + 4⟩ else
    let hull := B.hull ws
    let prepared := B.subdivision hull.out qs hws
    let answers := askSubdivision prepared.out.locate qs
    ⟨answers.out, hull.steps + prepared.steps + answers.steps + 12⟩

theorem GeometricSupport.queryOrder (B : GeometricSupport) (ws : List Write) (qs : List TaggedQuery) :
    (B.run ws qs).out.map Prod.fst = qs := by
  by_cases h : ws = []
  · simp [run, h, List.map_map, Function.comp_def]
  · simp [run, h, askSubdivision_out, List.map_map, Function.comp_def]

theorem GeometricSupport.correct (B : GeometricSupport) (ws : List Write) (qs : List TaggedQuery)
    (a : Answer) (ha : a ∈ (B.run ws qs).out) : Best a.1.query.point (fun w => w ∈ ws) a.2 := by
  by_cases h : ws = []
  · subst ws
    simp only [run, dite_true, List.mem_map] at ha
    obtain ⟨q, _, rfl⟩ := ha
    simp [Best]
  · let hull := B.hull ws
    let loc := (B.subdivision hull.out qs h).out
    have ha' : a ∈ qs.map (fun q => (q, some (loc.locate q).out)) := by
      simpa only [run, dite_eq_right h, askSubdivision_out] using ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨hVert, hNeighbor⟩ := loc.contains q hq
    have hLocal := neighbors_suffice (hull.out.cone (loc.locate q).out hVert) q.query.point hNeighbor
    exact ⟨hull.out.fromInput _ hVert, fun other ho => hLocal other.lift ⟨other, ho, rfl⟩⟩

theorem GeometricSupport.steps (B : GeometricSupport) (ws : List Write) (qs : List TaggedQuery) :
    (B.run ws qs).steps ≤ (B.hullFactor + B.prepareFactor + B.queryFactor + 20) *
      (ws.length + qs.length) * ((ws.length + qs.length).log2 + 2) + 4 := by
  let M := ws.length + qs.length
  let H := M.log2 + 2
  have hH : 1 ≤ H := by change 1 ≤ M.log2 + 2; omega
  have hTimes : M ≤ M * H := Nat.le_mul_of_pos_right _ hH
  by_cases hws : ws = []
  · have hSize : qs.length ≤ M := Nat.le_add_left _ _
    have hBudget : 4 * M * H ≤ (B.hullFactor + B.prepareFactor + B.queryFactor + 20) * M * H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    simp only [run, dite_eq_left hws]
    change 4 * qs.length + 4 ≤ (B.hullFactor + B.prepareFactor + B.queryFactor + 20) * M * H + 4
    have hCharge : 4 * qs.length ≤ 4 * (M * H) := Nat.mul_le_mul_left _ (hSize.trans hTimes)
    exact Nat.add_le_add_right (hCharge.trans (by simpa only [Nat.mul_assoc] using hBudget)) 4
  · have hPos : 0 < ws.length := List.length_pos_iff.mpr hws
    have hBound : ws.length ≤ M := Nat.le_add_right _ _
    have hLog : ws.length.log2 ≤ M.log2 :=
      (Nat.le_log2 (hPos.trans_le hBound).ne').mpr ((Nat.log2_self_le hPos.ne').trans hBound)
    have hH' : ws.length.log2 + 2 ≤ H := Nat.add_le_add_right hLog _
    let hull := B.hull ws
    let prepared := B.subdivision hull.out qs hws
    have hHull : hull.steps ≤ B.hullFactor * M * H := (B.hullSteps ws).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hBound) hH')
    have hPrepare : prepared.steps ≤ B.prepareFactor * M * H :=
      (B.prepareSteps hull.out qs hws).trans (Nat.mul_le_mul_left _ hH')
    have hAsk := askSubdivision_steps prepared.out.locate qs (B.queryFactor * H)
      (fun q => (B.querySteps hull.out qs hws q).trans (Nat.mul_le_mul_left _ hH'))
    have hAskBound : (askSubdivision prepared.out.locate qs).steps ≤ B.queryFactor * M * H + 8 * M + 4 := calc
      _ ≤ qs.length * (B.queryFactor * H + 8) + 4 := hAsk
      _ ≤ M * (B.queryFactor * H + 8) + 4 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _
      _ = _ := by ring
    have hPosM : 0 < M := hPos.trans_le hBound
    simp only [run, dite_eq_right hws]
    change hull.steps + prepared.steps + (askSubdivision prepared.out.locate qs).steps + 12 ≤
      (B.hullFactor + B.prepareFactor + B.queryFactor + 20) * M * H + 4
    simp only [Nat.add_mul, Nat.mul_assoc] at hHull hPrepare hAskBound ⊢
    omega

def GeometricSupport.batch (B : GeometricSupport) : SupportBatch where
  run := B.run
  queryOrder := B.queryOrder
  correct := B.correct
  factor := B.hullFactor + B.prepareFactor + B.queryFactor + 20
  steps := B.steps

end ConvexLean.AreaBuckets
