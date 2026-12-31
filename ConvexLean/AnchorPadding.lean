import ConvexLean.AnchorCrossLower
import ConvexLean.HexagonPadding

/-! Padding keeps the forced empty-hexagon witnesses at prescribed input sizes. -/

namespace ConvexLean.InputPadding

open AnchorArc
open PathRepresentation
open scoped BigOperators

variable {n : ℕ} {P : Input n}

private theorem old_point_before (P : Input n) (a : Fin n) : (P.pt a).1 < farX P := by
  have h := Finset.single_le_sum (f := fun i : Fin n => |(P.pt i).1|)
    (fun i _ => abs_nonneg (P.pt i).1) (Finset.mem_univ a)
  unfold farX
  linarith only [h, le_abs_self (P.pt a).1]

theorem extended_extra_right (P : Input n) (hGP : Projection.GeneralPosition P) (t : ℕ)
    (z : Fin (n + t)) (hz : z ∉ Set.range (extend P hGP t).embed) (v : Fin n) :
    (P.pt v).1 < ((extend P hGP t).input.pt z).1 := by
  induction t with
  | zero => exact (hz ⟨z, rfl⟩).elim
  | succ t ih =>
    let R := extend P hGP t
    cases z using Fin.lastCases with
    | last =>
      change (P.pt v).1 < ((adjoin R.input).pt (Fin.last _)).1
      rw [adjoin_last, ← R.points v]
      exact old_point_before R.input (R.embed v)
    | cast z =>
      change (P.pt v).1 < ((adjoin R.input).pt z.castSucc).1
      rw [adjoin_point]
      exact ih z (by rintro ⟨x, hx⟩; exact hz ⟨x, by change (R.embed x).castSucc = _; rw [hx]⟩)

theorem Extended.emptyHexagon_map {m : ℕ} (R : Extended P m)
    (hFar : ∀ z ∉ Set.range R.embed, ∀ v, (P.pt v).1 < (R.input.pt z).1) (vs : List (Fin n)) :
    StandardHexagon R.input (vs.map R.embed) ↔ StandardHexagon P vs := by
  have hSet : pts R.input (vs.map R.embed).toFinset = pts P vs.toFinset := by rw [R.map_toFinset, R.pts_map]
  have hEmpty : IsEmptyHull R.input (vs.map R.embed).toFinset ↔ IsEmptyHull P vs.toFinset := by
    constructor
    · intro he v hv
      apply he (R.embed v)
      rw [hSet, R.points]
      exact hv
    · intro he z hZ
      rw [hSet] at hZ
      by_cases hz : z ∈ Set.range R.embed
      · obtain ⟨v, rfl⟩ := hz
        rw [R.points] at hZ
        exact he v hZ
      · let X := (R.input.pt z).1
        have hConvex : Convex ℝ {w : Point | w.1 < X} := convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear _
        have hSub : pts P vs.toFinset ⊆ {w : Point | w.1 < X} := by
          rintro w ⟨v, hv, rfl⟩
          exact hFar z hz v
        have hLess := convexHull_min hSub hConvex (interior_subset hZ)
        change (R.input.pt z).1 < (R.input.pt z).1 at hLess
        exact (lt_irrefl _) hLess
  unfold StandardHexagon InEmptyConvexPosition
  rw [List.length_map, R.ccw_map, hEmpty, hSet]
  constructor
  · rintro ⟨hLen, hNo, hCcw, hPos, hBefore⟩
    refine ⟨hLen, List.Nodup.of_map _ hNo, hCcw, hPos, ?_⟩
    intro a ha b hb
    have ha' : R.embed a ∈ (vs.map R.embed).tail := by
      rw [← List.map_tail]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    have hb' : R.embed b ∈ (vs.map R.embed).head? := by
      rw [List.head?_map]
      exact Option.mem_map.mpr ⟨b, hb, rfl⟩
    simpa only [R.points] using hBefore (R.embed a) ha' (R.embed b) hb'
  · rintro ⟨hLen, hNo, hCcw, hPos, hBefore⟩
    refine ⟨hLen, hNo.map R.embed.injective, hCcw, hPos, ?_⟩
    intro a ha b hb
    rw [← List.map_tail] at ha
    rw [List.head?_map] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Option.mem_map.mp hb
    simpa only [R.points] using hBefore x hx y hy

end ConvexLean.InputPadding

namespace ConvexLean.AnchorArc

open InputPadding PathRepresentation

theorem exists_emptyHexagon_lower_bound_padded (H t : ℕ) :
    ∃ P : Input (4 * 2 ^ H + t), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H + t))),
        D.Represents (StandardHexagon P) →
        ((2 : ℝ) ^ H) * (((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20)) ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  obtain ⟨P, hGP, _, hBound⟩ := exists_emptyHexagon_crossAnchor_lower_bound H
  let R := extend P hGP t
  refine ⟨R.input, R.generalPosition, ?_⟩
  intro N _ D hD
  have hRep : (D.restrict R.embed).Represents (StandardHexagon P) := fun w =>
    (D.spells_restrict_iff R.embed w).trans ((hD _).trans (R.emptyHexagon_map (extended_extra_right P hGP t) w))
  exact (hBound N (D.restrict R.embed) hRep).trans (by exact_mod_cast D.restrict_labeled_le R.embed)

theorem exists_emptyHexagon_lower_bound_any_size (n : ℕ) (hn : 4 ≤ n) :
    let H := (n / 4).log2
    ∃ P : Input n, Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin n)), D.Represents (StandardHexagon P) →
        ((2 : ℝ) ^ H) * (((H - 6 : ℕ) : ℝ) * ((2 : ℝ) ^ (H - 7) / 20)) ≤
          (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  let H := (n / 4).log2
  have hm : 0 < n / 4 := Nat.div_pos hn (by decide)
  have hBound : 4 * 2 ^ H ≤ n := (Nat.mul_le_mul_left 4 (Nat.log2_self_le hm.ne')).trans (by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have he : 4 * 2 ^ H + (n - 4 * 2 ^ H) = n := Nat.add_sub_of_le hBound
  have h := exists_emptyHexagon_lower_bound_padded H (n - 4 * 2 ^ H)
  rwa [he] at h

end ConvexLean.AnchorArc
