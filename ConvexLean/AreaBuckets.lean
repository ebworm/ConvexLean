import ConvexLean.AreaBlocks
import ConvexLean.AreaSupport

/-! Recover a maximizing write by aggregating the exact support queries
for the buckets of one area transition. -/

noncomputable section

namespace ConvexLean.AreaBuckets

open AreaBlocks (Block Key writeKeys queryKeys runQueryKeys)
open AreaEnvelope (Lift value)
open Cost (Counted)
open scoped Classical

structure Cut where
  time : Block
  key : Block

structure Write where
  id : Nat
  start : Nat
  stop : Nat
  key : Nat
  lift : Lift

structure Query where
  time : Nat
  lo : Nat
  hi : Nat
  point : Point

def Write.fits (w : Write) (q : Query) : Prop :=
  (w.start ≤ q.time ∧ q.time < w.stop) ∧ q.lo ≤ w.key ∧ w.key < q.hi

def Cut.writesAt (c : Cut) (ws : List Write) (k : Key) : List Write :=
  ws.filter (fun w => decide (k ∈ writeKeys w.start w.stop w.key c.time.base c.time.height c.key.base c.key.height))

def Cut.queryAt (c : Cut) (q : Query) : List Key :=
  queryKeys q.time q.lo q.hi c.time.base c.time.height c.key.base c.key.height

def DisjointWrites (ws : List Write) : Prop :=
  ∀ w ∈ ws, ∀ v ∈ ws, w ≠ v → w.key = v.key →
    ∀ t, w.start ≤ t → t < w.stop → v.start ≤ t → t < v.stop → False

theorem Cut.distinct_keys_in_bucket (c : Cut) {ws : List Write} (hDisj : DisjointWrites ws)
    (k : Key) {w v : Write} (hw : w ∈ c.writesAt ws k) (hv : v ∈ c.writesAt ws k)
    (hKey : w.key = v.key) : w = v := by
  obtain ⟨hw, hwKey⟩ := List.mem_filter.mp hw
  obtain ⟨hv, hvKey⟩ := List.mem_filter.mp hv
  have hwKeys := List.mem_product.mp (of_decide_eq_true hwKey)
  have hvKeys := List.mem_product.mp (of_decide_eq_true hvKey)
  have hwBound := AreaBlocks.pieces_inside hwKeys.1
  have hvBound := AreaBlocks.pieces_inside hvKeys.1
  have hAt : k.1.base < k.1.endAt := by
    unfold Block.endAt
    have hp : 0 < 2 ^ k.1.height := Nat.pow_pos (by decide)
    omega
  by_contra he
  exact hDisj w hw v hv he hKey k.1.base hwBound.2.2.1 (hAt.trans_le hwBound.2.2.2)
    hvBound.2.2.1 (hAt.trans_le hvBound.2.2.2)

def Best (q : Point) (eligible : Write → Prop) : Option Write → Prop
  | none => ∀ w, ¬ eligible w
  | some best => eligible best ∧ ∀ w, eligible w → value q w.lift ≤ value q best.lift

private theorem best_congr {q : Point} {p r : Write → Prop} {w : Option Write}
    (h : ∀ u, p u ↔ r u) : Best q p w → Best q r w := by
  cases w with
  | none => exact fun hNone u hu => hNone u ((h u).mpr hu)
  | some u => exact fun hBest => ⟨(h u).mp hBest.1, fun v hv => hBest.2 v ((h v).mpr hv)⟩

structure Oracle (c : Cut) (ws : List Write) (k : Key) where
  ask : Point → Counted (Option Write)
  correct (q : Point) : Best q (fun w => w ∈ c.writesAt ws k) (ask q).out

private def select (q : Point) (a b : Option Write) : Option Write :=
  match a, b with
  | none, b => b
  | a, none => a
  | some u, some v => if value q u.lift ≤ value q v.lift then some v else some u

private theorem select_best {q : Point} {p r : Write → Prop} {a b : Option Write}
    (hA : Best q p a) (hB : Best q r b) : Best q (fun w => p w ∨ r w) (select q a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun w hw => hw.elim (hA w) (hB w)
    | some v =>
      exact ⟨Or.inr hB.1, fun w hw => hB.2 w (hw.resolve_left (hA w))⟩
  | some u =>
    cases b with
    | none => exact ⟨Or.inl hA.1, fun w hw => hA.2 w (hw.resolve_right (hB w))⟩
    | some v =>
      by_cases h : value q u.lift ≤ value q v.lift
      · simp only [select, ite_eq_left h, Best]
        exact ⟨Or.inr hB.1, fun w hw => hw.elim (fun hp => (hA.2 w hp).trans h) (hB.2 w)⟩
      · simp only [select, ite_eq_right h, Best]
        exact ⟨Or.inl hA.1, fun w hw => hw.elim (hA.2 w)
          (fun hr => (hB.2 w hr).trans (le_of_not_ge h))⟩

private def askKeys {c : Cut} {ws : List Write} (oracle : ∀ k, Oracle c ws k) (q : Point) :
    List Key → Counted (Option Write)
  | [] => ⟨none, 4⟩
  | k :: ks =>
    let here := (oracle k).ask q
    let later := askKeys oracle q ks
    ⟨select q here.out later.out, here.steps + later.steps + 40⟩

private theorem askKeys_correct {c : Cut} {ws : List Write} (oracle : ∀ k, Oracle c ws k)
    (q : Point) (ks : List Key) : Best q (fun w => ∃ k ∈ ks, w ∈ c.writesAt ws k) (askKeys oracle q ks).out := by
  induction ks with
  | nil => simp [askKeys, Best]
  | cons k ks ih =>
    have h := select_best ((oracle k).correct q) ih
    apply best_congr (w := (select q ((oracle k).ask q).out (askKeys oracle q ks).out)) _ h
    intro w
    constructor
    · rintro (hw | ⟨k', hk', hw⟩)
      · exact ⟨k, List.mem_cons_self, hw⟩
      · exact ⟨k', List.mem_cons_of_mem _ hk', hw⟩
    · rintro ⟨k', hk', hw⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact Or.inl hw
      · exact Or.inr ⟨k', hk', hw⟩

private theorem askKeys_steps {c : Cut} {ws : List Write} (oracle : ∀ k, Oracle c ws k) (q : Point)
    (ks : List Key) (bound : Nat) (hBound : ∀ k ∈ ks, ((oracle k).ask q).steps ≤ bound) :
    (askKeys oracle q ks).steps ≤ (bound + 40) * ks.length + 4 := by
  induction ks with
  | nil => simp [askKeys]
  | cons k ks ih =>
    have hHead := hBound k List.mem_cons_self
    have hTail := ih fun k hk => hBound k (List.mem_cons_of_mem _ hk)
    simp only [askKeys, List.length_cons, Nat.mul_succ]
    omega

theorem Cut.eligible_iff_bucket {c : Cut} {ws : List Write} {w : Write} {q : Query}
    (hQuery : c.time.Holds q.time) (hWrites : ∀ v ∈ ws, c.key.Holds v.key) :
    (∃ k ∈ c.queryAt q, w ∈ c.writesAt ws k) ↔ w ∈ ws ∧ w.fits q := by
  constructor
  · rintro ⟨⟨timeBlock, keyBlock⟩, hQ, hW⟩
    obtain ⟨hw, hW⟩ := List.mem_filter.mp hW
    have hKey := hWrites w hw
    obtain ⟨hTimePiece, hKeyAnc⟩ := List.mem_product.mp (of_decide_eq_true hW)
    obtain ⟨hTimeAnc, hKeyPiece⟩ := List.mem_product.mp hQ
    have h₁ := AreaBlocks.pieces_inside hTimePiece
    have h₂ := AreaBlocks.pieces_inside hKeyPiece
    have h₃ := AreaBlocks.ancestor_holds hQuery hTimeAnc
    have h₄ := AreaBlocks.ancestor_holds hKey hKeyAnc
    exact ⟨hw, ⟨h₁.2.2.1.trans h₃.1, h₃.2.trans_le h₁.2.2.2⟩,
      h₂.2.2.1.trans h₄.1, h₄.2.trans_le h₂.2.2.2⟩
  · rintro ⟨hw, hFits⟩
    obtain ⟨k, ⟨hW, hQ⟩, _⟩ := (AreaBlocks.matching_keys_iff hQuery (hWrites w hw)).mpr hFits
    exact ⟨k, hQ, List.mem_filter.mpr ⟨hw, decide_eq_true hW⟩⟩

def cutQuery (c : Cut) (ws : List Write) (oracle : ∀ k, Oracle c ws k) (q : Query) : Counted (Option Write) :=
  let keys := runQueryKeys q.time q.lo q.hi c.time.base c.time.height c.key.base c.key.height
  let result := askKeys oracle q.point keys.out
  ⟨result.out, keys.steps + result.steps + 4⟩

theorem cutQuery_correct (c : Cut) (ws : List Write) (oracle : ∀ k, Oracle c ws k) (q : Query)
    (hQuery : c.time.Holds q.time) (hWrites : ∀ v ∈ ws, c.key.Holds v.key) :
    Best q.point (fun w => w ∈ ws ∧ w.fits q) (cutQuery c ws oracle q).out := by
  simp only [cutQuery, AreaBlocks.runQueryKeys_out]
  exact best_congr (fun _ => c.eligible_iff_bucket hQuery hWrites) (askKeys_correct oracle q.point (c.queryAt q))

theorem cutQuery_determinant_spec (c : Cut) (ws : List Write) (oracle : ∀ k, Oracle c ws k) (q : Query)
    (hQuery : c.time.Holds q.time) (hWrites : ∀ v ∈ ws, c.key.Holds v.key)
    (vector : Nat → Point) (score : Nat → ℝ)
    (hLift : ∀ w ∈ ws, w.lift = AreaEnvelope.write (vector w.id) (score w.id)) :
    match (cutQuery c ws oracle q).out with
    | none => ¬ ∃ w ∈ ws, w.fits q
    | some best => best ∈ ws ∧ best.fits q ∧ ∀ w ∈ ws, w.fits q →
        score w.id + PolygonArea.det (vector w.id) q.point ≤
          score best.id + PolygonArea.det (vector best.id) q.point := by
  have h := cutQuery_correct c ws oracle q hQuery hWrites
  cases he : (cutQuery c ws oracle q).out with
  | none =>
    rw [he] at h
    rintro ⟨w, hw, hFit⟩
    exact h w ⟨hw, hFit⟩
  | some best =>
    rw [he] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro w hw hFit
    have hMax := h.2 w ⟨hw, hFit⟩
    rw [hLift w hw, hLift best h.1.1, AreaEnvelope.value_write, AreaEnvelope.value_write] at hMax
    exact hMax

theorem cutQuery_steps (c : Cut) (ws : List Write) (oracle : ∀ k, Oracle c ws k) (q : Query)
    (bound : Nat) (hBound : ∀ k ∈ c.queryAt q, ((oracle k).ask q.point).steps ≤ bound) :
    (cutQuery c ws oracle q).steps ≤ 128 * (c.time.height + 1) * (c.key.height + 1) +
      (bound + 40) * ((c.time.height + 1) * (2 * c.key.height + 1)) + 8 := by
  have hCount : (c.queryAt q).length ≤ (c.time.height + 1) * (2 * c.key.height + 1) := by
    change ((AreaBlocks.ancestors q.time c.time.base c.time.height) ×ˢ
      (AreaBlocks.pieces q.lo q.hi c.key.base c.key.height)).length ≤ _
    rw [List.length_product, AreaBlocks.ancestors_length]
    exact Nat.mul_le_mul_left _ (AreaBlocks.pieces_length_linear _ _ _ _)
  have hBuild := AreaBlocks.runQueryKeys_steps q.time q.lo q.hi c.time.base c.time.height c.key.base c.key.height
  have hAsk := askKeys_steps oracle q.point (c.queryAt q) bound hBound
  have hScaled := Nat.mul_le_mul_left (bound + 40) hCount
  simp only [cutQuery, AreaBlocks.runQueryKeys_out]
  change _ + (askKeys oracle q.point (c.queryAt q)).steps + 4 ≤ _
  omega

end ConvexLean.AreaBuckets
