import ConvexLean.AreaPreparedCut
import ConvexLean.AreaCutLanguage
import ConvexLean.AreaUpperRunCut

/-! Every lifted write in a padded cut belongs to a real vertex of the ranked terrain. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets
open CutSchedule (Arrays program program_mem write_implies_initialized)
open Cost (Counted)
open CutSchedule.OfflineTimeTree (runCut runCut_record_ids)

noncomputable section

variable {n k : ℕ} {G : OrderedGraph (Fin k)}

theorem replay_padded_write_real {A : Arrays} {base : ℕ}
    (model : CutSchedule.Offset.Models G.padNat base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    (score : Nat → Option ℝ) (point right : Nat → Point) (anchor : Point)
    {w : Write} (hw : w ∈ replayAreaWrites A.side score point right anchor (runCut A).out) :
    base + w.key < k := by
  obtain ⟨t, flag, _, hRec, _, _⟩ := replayWrite_record A.side score (fun x => point x - anchor) right _ hw
  have hProgram := original_write_in_program A hG hRec
  have ht : t < A.side := ((program_mem A).mp hProgram).1
  obtain ⟨hx, start, hStart, hf⟩ := write_implies_initialized model hProgram
  have hAcross := (model.first hx (hStart.trans_lt ht)).mp hf
  exact (G.padNat.firstAcross_mem hAcross).2.choose

structure RankedGeometry (vertex : Fin k → Fin n) (vectors : Fin n → Point) : Prop where
  distinctX : Function.Injective fun i => (vectors (vertex i)).1
  noncollinear : ∀ u a b : Fin k, u ≠ a → u ≠ b → a ≠ b →
    orient (vectors (vertex u)) (vectors (vertex a)) (vectors (vertex b)) ≠ 0

theorem replay_padded_write_geometry {A : Arrays} {base : ℕ}
    (model : CutSchedule.Offset.Models G.padNat base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors)
    (score : Nat → Option ℝ) (right : Nat → Point) (anchor : Point) :
    let point := fun x => rankVector rankVertex vectors (base + x)
    ReplayWriteGeometry (replayAreaWrites A.side score point right anchor (runCut A).out) point := by
  intro point
  let ws := replayAreaWrites A.side score point right anchor (runCut A).out
  have hReal (w : Write) (hw : w ∈ ws) : base + w.key < k :=
    replay_padded_write_real model hG score point right anchor hw
  let rank (w : Write) (hw : w ∈ ws) : Fin k := ⟨base + w.key, hReal w hw⟩
  have hPoint (w : Write) (hw : w ∈ ws) : point w.key = vectors (vertex (rank w hw)) := by
    have h := hVertex (rank w hw)
    change rankVertex (base + w.key) = _ at h
    simp [point, rankVector, h]
  have hKeys (u : Write) (hu : u ∈ ws) (v : Write) (hv : v ∈ ws) (he : rank u hu = rank v hv) :
      u.key = v.key := Nat.add_left_cancel (congrArg Fin.val he)
  constructor
  · intro u hu v hv he
    rw [hPoint u hu, hPoint v hv] at he
    exact hKeys u hu v hv (geometry.distinctX he)
  · intro u hu a ha b hb hua hub hab
    rw [hPoint u hu, hPoint a ha, hPoint b hb]
    exact geometry.noncollinear _ _ _ (hua ∘ hKeys u hu a ha) (hub ∘ hKeys u hu b hb) (hab ∘ hKeys a ha b hb)

def readRankedUpperCutFrom (builder : UpperHullBuilder) {A : Arrays} {base : ℕ}
    (model : CutSchedule.Offset.Models G.padNat base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (height m : ℕ) (score : Nat → Option ℝ)
    (runtime : CutSchedule.OfflineTimeTree.Runtime) (hRuntime : runtime = (runCut A).out) :
    Counted (Vector (Option Write) m) :=
  let point := fun x => rankVector rankVertex vectors (base + x)
  let right := fun y => rankVector rankVertex vectors (base + A.side + y)
  replayUpperAreaCut builder height A.side m score point right (0, 0) runtime (by
    rw [hRuntime]
    exact replay_padded_write_geometry model hG vertex rankVertex hVertex vectors geometry score right (0, 0))

def readRankedUpperCut (builder : UpperHullBuilder) {A : Arrays} {base : ℕ}
    (model : CutSchedule.Offset.Models G.padNat base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (height m : ℕ) (score : Nat → Option ℝ) :
    Counted (Vector (Option Write) m) :=
  readRankedUpperCutFrom builder model hG vertex rankVertex hVertex vectors geometry height m score (runCut A).out rfl

theorem readRankedUpperCut_verified (builder : UpperHullBuilder) {A : Arrays} {base : ℕ}
    (model : CutSchedule.Offset.Models G.padNat base A) (hG : ∀ y x, A.g y = some x → x < A.side)
    (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (height m : ℕ) (score : Nat → Option ℝ)
    (hSize : 6 * A.side ≤ 2 ^ height) :
    let r := (runCut A).out
    let point := fun x => rankVector rankVertex vectors (base + x)
    let right := fun y => rankVector rankVertex vectors (base + A.side + y)
    let events := (replayEvents A.side score (fun x => point x - (0, 0)) right r).out
    let live := (compileLives r.records.length 0 events).out
    let result := readRankedUpperCut builder model hG vertex rankVertex hVertex vectors geometry height m score
    (∀ q ∈ live.queries, ∀ hId : q.id < m,
      AreaBuckets.Best q.query.point (fun w => w ∈ live.writes ∧ w.fits q.query) result.out[q.id]) ∧
    result.steps ≤ (8 * (builder.factor + 500070) + 2300) * ((2 ^ height + 1) * (height + 1) ^ 3) + 4 * m := by
  intro r point right events live result
  have hKeys : A.side ≤ 2 ^ height := by omega
  have hRecords : r.records.length ≤ 2 ^ height := by
    rw [← replayEvents_length A.side score (fun x => point x - (0, 0)) right r]
    exact (replayEvents_length_cut A hG score (fun x => point x - (0, 0)) right).trans hSize
  let writes := replay_padded_write_geometry model hG vertex rankVertex hVertex vectors geometry score right (0, 0)
  exact ⟨replayUpperAreaCut_correct builder height A.side m score point right (0, 0) r writes hRecords hKeys
      (runCut_record_ids A),
    replayUpperAreaCut_steps builder height A.side m score point right (0, 0) r writes hRecords hKeys⟩

end
end ConvexLean.AreaRecurrence
