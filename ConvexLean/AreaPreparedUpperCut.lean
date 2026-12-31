import ConvexLean.AreaPreparedCutLocal
import ConvexLean.AreaRankedUpperCut

/-! Use the ranked geometric bucket queries at the original sparse area ports. -/
namespace ConvexLean.AreaRecurrence

open AreaBuckets (UpperHullBuilder)
open Cost (Counted)
open CutSchedule.SparseCutRuns (Port Result)
open CutSchedule.OfflineTimeTree (runCut)
open CutSchedule.SparsePortOffsets (address)
open DyadicCuts (CutFamily CutIndex side)

noncomputable section

variable {H k n : Nat} {G : OrderedGraph (Fin k)}
variable (F : CutFamily G H) (hPad : k ≤ 2 ^ H) (hX : G.Capped)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin k) (test : Fin k → Fin k → Bool) (hTest : ∀ a b, test a b = true ↔ G.edge a b)

local notation "prep" => Cost.Counted.out (CutSchedule.SparseLiveAssembly.prepare F hG fallback test)
local notation "terrain" => preparedAssembly F hG fallback test

/-- Score one cut using the prepared directory shared by the whole anchor. -/
def applyPreparedUpperCutWithGraph (graph : CutSchedule.SparseLiveAssembly.Prepared H)
    (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (r : Result H)
    (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out) : Counted (Scores n) :=
  let score := fun id => (getPort graph read ⟨r.cut, id⟩).map Prefix.score
  let chosen := readRankedUpperCutFrom builder (F.models r.cut) (hG r.cut) vertex rankVertex hVertex vectors geometry
    (r.cut.1.val + 3) r.runtime.store.size score r.runtime hRuntime
  commitCut graph r rankVertex vectors read write chosen

def applyPreparedUpperCutFrom (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (r : Result H)
    (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out) : Counted (Scores n) :=
  applyPreparedUpperCutWithGraph F hG prep builder vertex rankVertex hVertex vectors geometry read write r hRuntime

def applyPreparedUpperCut (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (cut : CutIndex H) : Counted (Scores n) :=
  applyPreparedUpperCutFrom F hG fallback test builder vertex rankVertex hVertex vectors geometry read write
    ⟨cut, (runCut (F.arrays cut)).out⟩ rfl

theorem applyPreparedUpperCutFrom_size (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (r : Result H)
    (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out) :
    (applyPreparedUpperCutFrom F hG fallback test builder vertex rankVertex hVertex vectors geometry read write r hRuntime).out.size =
      write.size :=
  commitCut_size prep r rankVertex vectors read write _

theorem applyPreparedUpperCutFrom_unchanged (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (r : Result H)
    (hRuntime : r.runtime = (runCut (F.arrays r.cut)).out) (p : Port H) {a : ℕ}
    (hp : address (prep).offsets p = some a) (hSize : a < write.size)
    (hOther : p.cut ≠ r.cut ∨ ∀ y lo hi, (.query y lo hi, some p.id) ∉ r.runtime.records) :
    getPort prep (applyPreparedUpperCutFrom F hG fallback test builder vertex rankVertex hVertex vectors geometry read write
      r hRuntime).out p = getPort prep write p :=
  commitCut_get_unchanged prep r rankVertex vectors read write _ p (prepared_address_injective F hG fallback test) hp hSize hOther

private theorem cutHeight_bound (cut : CutIndex H) : 6 * (F.arrays cut).side ≤ 2 ^ (cut.1.val + 3) := by
  rw [F.side_eq cut, side, pow_add]
  simpa only [Nat.mul_comm (2 ^ cut.1.val) (2 ^ 3)] using Nat.mul_le_mul_right (2 ^ cut.1.val) (by decide : 6 ≤ 2 ^ 3)

include hPad hX hTest in
theorem applyPreparedUpperCut_optimal (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (i : ArrivingPort terrain)
    (outputs : DepartingPort terrain → List (Fin n) → Prop)
    {a : Nat} (hAddr : address (prep).offsets i.physical.port = some a) (hWithin : a < write.size)
    (hTail : ∀ o vs, (physicalPorts terrain vertex).cross o i → outputs o vs → ∃ before, vs = before ++ [vertex o.rank])
    (hStates : ∀ o, (physicalPorts terrain vertex).cross o i →
      Best vectors (vertex o.rank) (outputs o) (getPort prep read o.physical.port)) :
    Best vectors (vertex i.rank) ((physicalPorts terrain vertex).InputWords outputs i)
      (getPort prep (applyPreparedUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry read write
        i.physical.port.cut).out i.physical.port) := by
  let cut := i.physical.port.cut
  let score := fun id => (getPort prep read ⟨cut, id⟩).map Prefix.score
  let m := (runCut (F.arrays cut)).out.store.size
  let chosen := readRankedUpperCut builder (F.models cut) (hG cut) vertex rankVertex hVertex vectors geometry
    (cut.1.val + 3) m score
  refine commitPreparedCut_optimal F hPad hX hG fallback test hTest vertex rankVertex hVertex vectors read write i outputs
    hAddr hWithin hTail hStates chosen ?_
  have hGood := (readRankedUpperCut_verified builder (F.models cut) (hG cut) vertex rankVertex hVertex vectors geometry
    (cut.1.val + 3) m score (cutHeight_bound F cut)).1
  have hZero : ((0, 0) : Point) = 0 := rfl
  simpa only [hZero, sub_zero, F.side_eq cut, AreaBuckets.replayEvents_length, cut] using hGood

theorem applyPreparedUpperCut_steps (builder : UpperHullBuilder) (vertex : Fin k → Fin n) (rankVertex : RankMap n)
    (hVertex : ∀ v : Fin k, rankVertex v.val = some (vertex v)) (vectors : Fin n → Point)
    (geometry : RankedGeometry vertex vectors) (read write : Scores n) (cut : CutIndex H) :
    let r := (runCut (F.arrays cut)).out
    (applyPreparedUpperCut F hG fallback test builder vertex rankVertex hVertex vectors geometry read write cut).steps ≤
      (8 * (builder.factor + 500070) + 2400) * ((2 ^ (cut.1.val + 3) + 1) * (cut.1.val + 4) ^ 3) + 4 * r.store.size := by
  intro r
  let t := cut.1.val + 3
  let W := (2 ^ t + 1) * (t + 1) ^ 3
  let score := fun id => (getPort prep read ⟨cut, id⟩).map Prefix.score
  let chosen := readRankedUpperCut builder (F.models cut) (hG cut) vertex rankVertex hVertex vectors geometry
    t r.store.size score
  have hRead := (readRankedUpperCut_verified builder (F.models cut) (hG cut) vertex rankVertex hVertex vectors geometry
    t r.store.size score (cutHeight_bound F cut)).2
  have hRecords : r.records.length ≤ 2 ^ t := by
    have h := AreaBuckets.replayEvents_length_cut (F.arrays cut) (hG cut) score (fun _ => (0, 0)) (fun _ => (0, 0))
    rw [AreaBuckets.replayEvents_length] at h
    exact h.trans (cutHeight_bound F cut)
  have hW : 2 ^ t + 1 ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hCommit := commitCut_steps prep (⟨cut, r⟩ : Result H) rankVertex vectors read write chosen
  change (commitCut prep (⟨cut, r⟩ : Result H) rankVertex vectors read write chosen).steps ≤
    (8 * (builder.factor + 500070) + 2400) * W + 4 * r.store.size
  have hWrite : 80 * r.records.length + 12 ≤ 100 * W := by omega
  calc
    _ ≤ chosen.steps + (80 * r.records.length + 12) := by simpa only [Nat.add_assoc] using hCommit
    _ ≤ ((8 * (builder.factor + 500070) + 2300) * W + 4 * r.store.size) + 100 * W :=
      Nat.add_le_add hRead hWrite
    _ = _ := by ring

end
end ConvexLean.AreaRecurrence
