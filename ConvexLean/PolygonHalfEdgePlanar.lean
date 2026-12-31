import ConvexLean.PolygonHalfEdgeCycles
import ConvexLean.PilotCount

namespace ConvexLean.PolygonVisibility.HalfEdge

variable {n m : Nat}

theorem planar_edge_density (P : Input n) (edges : Edges n m)
    (hX : Function.Injective fun a => (P.pt a).1) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hEmbedded : Pilot.NoCrossing P edges.toList.toFinset) : m ≤ 3*n := by
  have h := Pilot.edge_card_le_three_mul P edges.toList.toFinset hX
    (fun e he => hRight e (List.mem_toFinset.mp he)) hEmbedded
  rwa [List.toFinset_card_of_nodup hNo,Vector.length_toList] at h

theorem extractFaceCycles_planar_steps (P : Input n) (edges : Edges n m)
    (hX : Function.Injective fun a => (P.pt a).1) (hNo : edges.toList.Nodup)
    (hRight : ∀ e ∈ edges.toList, (P.pt e.1).1 < (P.pt e.2).1)
    (hEmbedded : Pilot.NoCrossing P edges.toList.toFinset) :
    (extractFaceCycles P edges).steps ≤ 4000*((n+1)*(n.log2+2)) := by
  have hSize := planar_edge_density P edges hX hNo hRight hEmbedded
  have hDarts : 2*m ≤ 6*n := by omega
  have hPow : 2*m < 2^(n.log2+4) := by
    calc
      _ ≤ 8*n := by omega
      _ < 8*2^(n.log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
      _ = _ := by rw [show n.log2+4 = n.log2+1+3 by omega,Nat.pow_add]; ring
  have hLog : (2*m).log2+2 ≤ 3*(n.log2+2) := by
    by_cases h : 2*m = 0
    · simp [h]; omega
    · have h' := (Nat.log2_lt h).mpr hPow
      omega
  have hMax : max 1 (2*m) ≤ 6*(n+1) := max_le (by omega) (by omega)
  have hSort := Nat.mul_le_mul (Nat.mul_le_mul_left 128 hLog) hMax
  have hNormalize : 128*(3*(n.log2+2))*(6*(n+1)) = 2304*((n+1)*(n.log2+2)) := by ring
  rw [hNormalize] at hSort
  have hOther : 216*m+24*n+48 ≤ 696*(n+1) := by omega
  have hLinear : n+1 ≤ (n+1)*(n.log2+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hMisc := hOther.trans (Nat.mul_le_mul_left 696 hLinear)
  have hc := (extractFaceCycles_verified P edges).2.2
  omega

end ConvexLean.PolygonVisibility.HalfEdge
