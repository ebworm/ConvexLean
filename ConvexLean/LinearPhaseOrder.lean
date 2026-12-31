import ConvexLean.LinearArcIndex

/-! Stable counting by phase preserves local topological order. The
    resulting vertex array can use linear indexed arc compilation. -/
namespace ConvexLean.PathRepresentation.ArcList

open CutSchedule Cost

variable {N A : Type*} [DecidableEq N] {D : LabeledDAG N A}

structure PhaseOrder (L : ArcList D) where
  nodes : List N
  phase : N → ℕ
  phaseCapacity : ℕ
  raw : N → ℕ
  capacity : ℕ
  phase_bound : ∀ u ∈ nodes, phase u < phaseCapacity
  raw_bound : ∀ u ∈ nodes, raw u < capacity
  raw_injective : ∀ u ∈ nodes, ∀ v ∈ nodes, raw u = raw v → u = v
  distinct : nodes.Nodup
  inside : nodes.Pairwise (fun a b => phase a = phase b → D.rank a ≤ D.rank b)
  across : ∀ u ∈ nodes, ∀ v ∈ nodes, phase u < phase v → D.rank u ≤ D.rank v
  endpoints : ∀ u v, D.arc u v → u ∈ nodes ∧ v ∈ nodes
  source_mem : D.source ∈ nodes
  sink_mem : D.sink ∈ nodes

variable {L : ArcList D} (R : PhaseOrder L)

def PhaseOrder.run : Counted (List N) := arrange R.phaseCapacity R.phase R.nodes

theorem PhaseOrder.perm : R.run.out.Perm R.nodes := arrange_perm _ _ _ R.phase_bound

theorem PhaseOrder.ordered : R.run.out.Pairwise (fun a b => D.rank a ≤ D.rank b) := by
  rw [PhaseOrder.run,arrange_out,List.pairwise_flatten]
  constructor
  · intro row hR
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
    apply (R.inside.filter _).imp_of_mem
    intro a b ha hb h
    have hA : R.phase a = i.val := of_decide_eq_true (List.mem_filter.mp ha).2
    have hB : R.phase b = i.val := of_decide_eq_true (List.mem_filter.mp hb).2
    exact h (hA.trans hB.symm)
  · rw [List.pairwise_ofFn]
    intro i j hij a ha b hb
    obtain ⟨ha,hA⟩ := List.mem_filter.mp ha
    obtain ⟨hb,hB⟩ := List.mem_filter.mp hb
    exact R.across a ha b hb (by simpa only [of_decide_eq_true hA,of_decide_eq_true hB] using show i.val < j.val from hij)

def PhaseOrder.order : BoundedOrder L where
  nodes := R.run.out.toArray
  raw := R.raw
  capacity := R.capacity
  raw_bound u h := R.raw_bound u (R.perm.mem_iff.mp (by simpa using h))
  raw_injective u hu v hv he :=
    R.raw_injective u (R.perm.mem_iff.mp (by simpa using hu)) v (R.perm.mem_iff.mp (by simpa using hv)) he
  distinct := by simpa using R.perm.symm.nodup R.distinct
  sorted := by simpa using R.ordered
  endpoints u v h := by
    obtain ⟨hu,hv⟩ := R.endpoints u v h
    exact ⟨by simpa using R.perm.mem_iff.mpr hu,by simpa using R.perm.mem_iff.mpr hv⟩
  source_mem := by simpa using R.perm.mem_iff.mpr R.source_mem
  sink_mem := by simpa using R.perm.mem_iff.mpr R.sink_mem

theorem PhaseOrder.steps :
    R.run.steps + R.order.rows.steps ≤
      52*L.edges.length+48*R.nodes.length+8*R.phaseCapacity+4*R.capacity+40 := by
  have hRun := arrange_steps R.phaseCapacity R.phase R.nodes
  have hIndex := R.order.rows_steps
  have hSize : R.order.nodes.size = R.nodes.length := by
    simpa only [PhaseOrder.order,List.size_toArray] using R.perm.length_eq
  have hCapacity : R.order.capacity = R.capacity := rfl
  change R.run.steps = 16*R.nodes.length+8*R.phaseCapacity+8 at hRun
  rw [hRun]
  omega

end ConvexLean.PathRepresentation.ArcList
