import ConvexLean.CoordinateCost
import ConvexLean.ScheduleCost
import ConvexLean.Solve
import ConvexLean.Turns

noncomputable section
namespace ConvexLean.Program

open Cost (Counted)
open Scan (Edge Walk)
open SweepCost (edgeCount)

variable {n : Nat}

/-- The ordinary maximum convex subset program with its real RAM charge.
    The shear and directed-edge schedule are both built once. -/
def run (P : Input n) : Counted (List (Fin n)) :=
  let coordinates := CoordinateCost.run P
  let prepared := ScheduleCost.prepare coordinates.out
  let solved := Solve.execute prepared.out.starts prepared.out.capacity prepared.out.blocks
  ⟨solved.out, coordinates.steps + prepared.steps + solved.steps + 16⟩

private theorem schedule_edges (P : Input n) : edgeCount (Directions.schedule P) = n * (n - 1) := by
  rw [SweepCost.edgeCount_eq_flatten_length, Directions.schedule_flatten_length]

theorem run_out (P : Input n) :
    (run P).out = (Solve.fromBlocks (Directions.schedule (sheared P))).out := by
  simp [run, Solve.fromBlocks, CoordinateCost.run_out, ScheduleCost.prepare_out, schedule_edges]

theorem run_steps (P : Input n) : (run P).steps ≤ 1056 * (n + 1) ^ 3 := by
  let Q := (CoordinateCost.run P).out
  let prepared := ScheduleCost.prepare Q
  let bs := Directions.schedule Q
  have hx : Function.Injective (fun i => (Q.pt i).1) := by
    simpa [Q, CoordinateCost.run_out] using sheared_x_injective P
  have hsafe : ∀ b ∈ bs, Scan.Safe b := Directions.schedule_safe hx
  have he : edgeCount bs ≤ n * n := by
    rw [show edgeCount bs = n * (n - 1) from schedule_edges Q]
    exact Nat.mul_le_mul_left n (by omega)
  have hb : bs.length ≤ edgeCount bs :=
    SweepCost.length_le_edgeCount bs (Directions.schedule_grouped Q).nonempty
  have hsolve := Solve.fromBlocks_steps bs hsafe he hb
  have hexecute : (Solve.execute prepared.out.starts prepared.out.capacity prepared.out.blocks).steps ≤
      (Solve.fromBlocks bs).steps := by
    simp only [prepared, bs, ScheduleCost.prepare_out, Solve.fromBlocks, schedule_edges]
    exact Nat.le_add_left _ _
  have hcoord := CoordinateCost.run_steps P
  have hprepare : prepared.steps ≤ 640 * (n + 1) ^ 3 := ScheduleCost.prepare_steps Q
  have hcubic : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (by omega)
  have hpow : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
    rw [show (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) from rfl]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change (CoordinateCost.run P).steps + prepared.steps +
    (Solve.execute prepared.out.starts prepared.out.capacity prepared.out.blocks).steps + 16 ≤ _
  omega

/-- Transfer the two single-turn correspondences through the coordinate shear
    and the concrete shared schedule. -/
theorem run_optimal_of_walks (P : Input n)
    (sound : ∀ (p : Fin n) (es : List (Edge (Fin n))),
      Walk p (Directions.schedule (sheared P)) p es → 3 ≤ es.length →
      (es.map Prod.fst).Nodup ∧ CCW (sheared P) (es.map Prod.fst) ∧
        InConvexPosition (pts (sheared P) (es.map Prod.fst).toFinset))
    (complete : ∀ (s : Finset (Fin n)), InConvexPosition (pts (sheared P) s) → 3 ≤ s.card →
      ∃ p es, Walk p (Directions.schedule (sheared P)) p es ∧ s.card ≤ es.length) :
    Optimal P (run P).out := by
  rw [run_out]
  apply Solve.fromBlocks_optimal P _ (Directions.schedule_safe (sheared_x_injective P))
  · intro p es hw hlen
    obtain ⟨hn, hOrder, hValid⟩ := sound p es hw hlen
    exact ⟨hn, (ccw_sheared_iff P _).mp hOrder, (position_sheared_iff P _).mp hValid⟩
  · intro s hs hlen
    exact complete s ((position_sheared_iff P s).mpr hs) hlen

end ConvexLean.Program

namespace ConvexLean

/-- The maximum convex subset in counterclockwise order, expressed using the
    original input indices. -/
def solve {n : Nat} (P : Input n) : List (Fin n) := (Program.run P).out

theorem solve_verified {n : Nat} (P : Input n) :
    Optimal P (solve P) ∧ (Program.run P).steps ≤ 1056 * (n + 1) ^ 3 := by
  let Q := sheared P
  have hx := sheared_x_injective P
  exact ⟨Program.run_optimal_of_walks P (sweep_sound Q hx) (sweep_complete Q hx), Program.run_steps P⟩

theorem solve_optimal {n : Nat} (P : Input n) : Optimal P (solve P) := (solve_verified P).1

end ConvexLean
