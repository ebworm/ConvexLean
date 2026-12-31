import ConvexLean.SparseLiveAnchor
import ConvexLean.LinearPhaseOrder

/-! Candidate vertices and disjoint raw address bands for the physically
    assembled graph. A choice inherits its outgoing auxiliary port's ID. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open Cost (Counted)
open DyadicCuts

def midpoint {H : ℕ} (i : CutIndex H) : ℕ := base i + side i

theorem midpoint_pos {H : ℕ} (i : CutIndex H) : 0 < midpoint i :=
  (Nat.pow_pos (by decide)).trans_le (Nat.le_add_left _ _)

theorem midpoint_lt {H : ℕ} (i : CutIndex H) : midpoint i < 2 ^ H := by
  let j := i.2.val
  let s := side i
  let limit := 2 ^ (H-(i.1.val+1))
  have hS : 0 < s := Nat.pow_pos (by decide)
  have hJ : j+1 ≤ limit := Nat.succ_le_of_lt i.2.isLt
  have hCalc : limit*(2*s) = 2^H := by
    change 2^(H-(i.1.val+1))*(2*2^i.1.val) = 2^H
    rw [← Nat.pow_succ',← Nat.pow_add,Nat.sub_add_cancel (Nat.succ_le_of_lt i.1.isLt)]
  have hLt : (2*j+1)*s < (j+1)*(2*s) := by
    calc
      (2*j+1)*s < (2*(j+1))*s := Nat.mul_lt_mul_of_pos_right (by omega) hS
      _ = (j+1)*(2*s) := by ring
  change 2*j*s+s < _
  rw [← Nat.succ_mul,← hCalc]
  exact hLt.trans_le (Nat.mul_le_mul_right _ hJ)

theorem midpoint_injective {H : ℕ} : Function.Injective (midpoint : CutIndex H → ℕ) := by
  intro i j hIJ
  have hv := midpoint_lt i
  have hPos := midpoint_pos i
  let u : Fin (2^H) := ⟨midpoint i-1,by omega⟩
  let v : Fin (2^H) := ⟨midpoint i,hv⟩
  have huv : u < v := by change midpoint i-1 < midpoint i; omega
  obtain ⟨k,_,hk⟩ := padded_separates_uniquely le_rfl huv
  have hI : u.val ∈ (Offset.cut (base i) (side i)).left ∧ v.val ∈ (Offset.cut (base i) (side i)).right := by
    have hs : 0 < side i := Nat.pow_pos (by decide)
    simp only [Offset.cut,Finset.mem_Ico,u,v,midpoint]
    omega
  have hJ : u.val ∈ (Offset.cut (base j) (side j)).left ∧ v.val ∈ (Offset.cut (base j) (side j)).right := by
    have hs : 0 < side j := Nat.pow_pos (by decide)
    change midpoint i = base j+side j at hIJ
    simp only [Offset.cut,Finset.mem_Ico,u,v,hIJ]
    omega
  exact (hk i hI).trans (hk j hJ).symm

def localNodes {H : ℕ} (ports : Lists H) (v : ℕ) : List (Node H) :=
  [.initial v] ++ (ports.inputs v).map (fun p => .arrived v p.port) ++
    (List.range (ports.outputs v).length).map (Node.choice v)

def auxNodes {H : ℕ} (r : Result H) : List (Node H) :=
  (List.range r.runtime.store.size).map fun j => .auxiliary ⟨r.cut,j⟩

def arenaNodes {H : ℕ} (n : ℕ) (q : SparseLiveAssembly.Prepared H) : List (Node H) :=
  [.source,.sink] ++ q.runs.flatMap auxNodes ++ (List.range n).flatMap (localNodes q.ports)

def choiceColumns {H : ℕ} (n : ℕ) (ports : Lists H) : Array (Array (AtVertex H)) :=
  Array.ofFn fun v : Fin n => (ports.outputs v.val).toArray

def rawCapacity {H : ℕ} (n : ℕ) (q : SparseLiveAssembly.Prepared H) : ℕ :=
  2+n+3*q.offsets.total

def rawCode {H : ℕ} (n : ℕ) (q : SparseLiveAssembly.Prepared H) (cols : Array (Array (AtVertex H))) :
    Node H → ℕ
  | .source => 0
  | .sink => 1
  | .initial v => 2+v
  | .auxiliary p => 2+n+(SparsePortOffsets.address q.offsets p).getD 0
  | .arrived _ p => 2+n+q.offsets.total+(SparsePortOffsets.address q.offsets p).getD 0
  | .choice v j =>
    let addr := (((cols.getD v #[])[j]?).map AtVertex.port).bind (SparsePortOffsets.address q.offsets)
    2+n+2*q.offsets.total+addr.getD 0

def arenaStride {H : ℕ} (q : SparseLiveAssembly.Prepared H) : ℕ :=
  q.offsets.total + totalRecords q.runs + 4

def arenaRank {H : ℕ} (n : ℕ) (q : SparseLiveAssembly.Prepared H) (a : Node H) : ℕ :=
  phase n a * arenaStride q + subrank a

theorem arena_rank_lt {H n : ℕ} {q : SparseLiveAssembly.Prepared H} {a b : Node H}
    (ha : subrank a < arenaStride q) (h : Advances n a b) : arenaRank n q a < arenaRank n q b := by
  rcases h with hP | ⟨hP,hR⟩
  · have hd := Nat.mul_le_mul_right (arenaStride q) (Nat.succ_le_of_lt hP)
    rw [Nat.succ_mul] at hd
    unfold arenaRank
    omega
  · simp only [arenaRank,hP,Nat.add_lt_add_iff_left,hR]

end ConvexLean.CutSchedule.SparseCutRuns
