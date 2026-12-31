import ConvexLean.Spec
import ConvexLean.SweepCost
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Image
import Init.Data.List.Nat.Pairwise

namespace ConvexLean.Solve

open Cost (Counted)
open Scan (Edge Walk)
open SweepCost (Selection edgeCount returnScore scanStarts selectionScore)

variable {n : ℕ}

private def finish (starts : List (Fin n)) : Option (Selection n) → Counted (List (Fin n))
  | none => ⟨starts.take 2, 16⟩
  | some chosen =>
    match chosen.path with
    | none => ⟨starts.take 2, 16⟩
    | some es => ⟨es.map Prod.fst, 8 * chosen.length + 16⟩

/-- Consume a prepared schedule and reuse its starts and capacity. -/
def execute (starts : List (Fin n)) (capacity : ℕ) (bs : List (List (Edge (Fin n)))) :
    Counted (List (Fin n)) :=
  let result := scanStarts capacity bs starts none
  let final := finish starts result.out
  ⟨final.out, result.steps + final.steps⟩

/-- Run all starts against the same schedule. Only improvements reconstruct
    a path. Mapping its edge sources omits the closing copy of the start. -/
def fromBlocks (bs : List (List (Edge (Fin n)))) : Counted (List (Fin n)) :=
  let starts := List.finRange n
  let edges := edgeCount bs
  let result := execute starts (edges + 1) bs
  ⟨result.out, 12 * (bs.length + edges + n + 1) + result.steps⟩

private theorem position_pair (a b : Point) (hab : a ≠ b) :
    InConvexPosition ({a, b} : Set Point) := by
  rw [position_iff]
  have left (x y : Point) (hne : x ≠ y) :
      x ∉ convexHull ℝ (({x, y} : Set Point) \ {x}) := by
    intro hx
    have hs : ({x, y} : Set Point) \ {x} ⊆ {y} := by
      intro z ⟨hz, hne'⟩
      rcases (show z = x ∨ z = y by simpa using hz) with he | he
      · exact (hne' (Set.mem_singleton_iff.mpr he)).elim
      · exact Set.mem_singleton_iff.mpr he
    have hx' := convexHull_mono hs hx
    rw [convexHull_singleton] at hx'
    exact hne (Set.mem_singleton_iff.mp hx')
  intro x hx
  rcases (show x = a ∨ x = b by simpa using hx) with hxa | hxb
  · rw [hxa]
    exact left a b hab
  · have hpair : ({a, b} : Set Point) = {b, a} := by ext z; simp [or_comm]
    rw [hxb, hpair]
    exact left b a hab.symm

theorem short_order (P : Input n) (vs : List (Fin n)) (h : vs.length ≤ 2) :
    CCW P vs := by
  intro a b c hsub
  have hlen := hsub.length_le
  simp at hlen
  omega

theorem short_position (P : Input n) (vs : List (Fin n))
    (hn : vs.Nodup) (hl : vs.length ≤ 2) : InConvexPosition (pts P vs.toFinset) := by
  cases vs with
  | nil => simp [pts, position_iff]
  | cons a xs =>
    cases xs with
    | nil => simp [pts, position_iff, convexHull_empty]
    | cons b xs =>
      cases xs with
      | nil =>
        have hab : a ≠ b := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
        simpa [pts, List.toFinset_cons, Set.image_insert_eq] using
          position_pair (P.pt a) (P.pt b) (fun he => hab (P.distinct he))
      | cons c xs => simp at hl

private theorem returnScore_ge_walk (p : Fin n) (capacity : ℕ)
    (bs : List (List (Edge (Fin n)))) (h : ∀ b ∈ bs, Scan.Safe b)
    (es : List (Edge (Fin n))) (hw : Walk p bs p es) :
    es.length ≤ returnScore p capacity bs := by
  have hm := (Scan.run_walk_spec p bs h p es.length).mpr ⟨es, hw, Nat.le_refl _⟩
  rw [← Witness.score_run p capacity bs] at hm
  obtain ⟨k, hk, hlen⟩ := hm
  cases hs : (Witness.run p capacity bs).get p with
  | none => simp [Witness.State.score, hs] at hk
  | some z =>
    have hzk : z.length = k := by simpa [Witness.State.score, hs] using hk
    simpa [returnScore, hs, hzk] using hlen

private theorem saved_path (bs : List (List (Edge (Fin n)))) (h : ∀ b ∈ bs, Scan.Safe b)
    (starts : List (Fin n)) (sel : Selection n)
    (hsel : (scanStarts (edgeCount bs + 1) bs starts none).out = some sel) :
    ∃ es, sel.path = some es ∧ Walk sel.start bs sel.start es ∧ es.length = sel.length ∧
      3 ≤ sel.length ∧ sel.length ≤ edgeCount bs := by
  obtain hnone | ⟨_, hlarge, hscore, hpath⟩ := SweepCost.scanStarts_fromRun bs h starts none sel hsel
  · simp at hnone
  · let s := Witness.run sel.start (edgeCount bs + 1) bs
    have hs : s.score sel.start = some sel.length := by
      change sel.length = (s.get sel.start).elim 0 Witness.Slot.length at hscore
      cases hz : s.get sel.start with
      | none => simp [hz] at hscore; omega
      | some z => simpa [Witness.State.score, hz] using congrArg some hscore.symm
    obtain ⟨es, hr, hw, hl⟩ := Witness.path_exists (Witness.run_valid _ _ _ h) sel.start sel.length hs
    refine ⟨es, hpath.trans hr, hw, hl, by omega, ?_⟩
    exact hl ▸ hw.1.length_le_sum

/-- The scan uses a geometric correspondence only at its two boundaries.
    Soundness gives output order and convex position. Completeness needs a
    closed walk for each feasible choice with at least three vertices. -/
theorem fromBlocks_optimal (P : Input n) (bs : List (List (Edge (Fin n))))
    (hSafe : ∀ b ∈ bs, Scan.Safe b)
    (sound : ∀ (p : Fin n) (es : List (Edge (Fin n))), Walk p bs p es → 3 ≤ es.length →
      (es.map Prod.fst).Nodup ∧ CCW P (es.map Prod.fst) ∧
        InConvexPosition (pts P (es.map Prod.fst).toFinset))
    (complete : ∀ (s : Finset (Fin n)), InConvexPosition (pts P s) → 3 ≤ s.card →
      ∃ p es, Walk p bs p es ∧ s.card ≤ es.length) :
    Optimal P (fromBlocks bs).out := by
  let starts := List.finRange n
  let cap := edgeCount bs + 1
  let best := (scanStarts cap bs starts none).out
  have hbest {s : Finset (Fin n)} (hpos : InConvexPosition (pts P s)) (hlen : 3 ≤ s.card) :
      s.card ≤ selectionScore best := by
    obtain ⟨p, es, hw, hk⟩ := complete s hpos hlen
    exact hk.trans ((returnScore_ge_walk p cap bs hSafe es hw).trans
      (SweepCost.returnScore_le_scanStarts cap bs starts none p (List.mem_finRange p)))
  change Optimal P (finish starts best).out
  cases hsel : best with
  | none =>
    have hn : (starts.take 2).Nodup := (List.nodup_finRange n).sublist (List.take_sublist ..)
    have hlen : (starts.take 2).length = min 2 n := by simp [starts]
    have ht : (starts.take 2).length ≤ 2 := hlen ▸ Nat.min_le_left 2 n
    refine ⟨hn, short_order P _ ht, short_position P _ hn ht, ?_⟩
    intro s hpos
    change s.card ≤ (starts.take 2).length
    have hn' : s.card ≤ n := by simpa using s.card_le_univ
    have h2 : s.card ≤ 2 := by
      by_contra hfail
      have hh := hbest hpos (by omega)
      rw [hsel] at hh
      change s.card ≤ 2 at hh
      exact hfail hh
    exact hlen ▸ Nat.le_min.mpr ⟨h2, hn'⟩
  | some sel =>
    obtain ⟨es, hp, hw, hl, hlarge, _⟩ := saved_path bs hSafe starts sel hsel
    have hlong : 3 ≤ es.length := hl ▸ hlarge
    obtain ⟨hn, hOrder, hPos⟩ := sound sel.start es hw hlong
    have hfin : (finish starts (some sel)).out = es.map Prod.fst := by
      simp [finish, hp]
    rw [hfin]
    refine ⟨hn, hOrder, hPos, ?_⟩
    intro s hpos
    rw [List.length_map, hl]
    by_cases hge : 3 ≤ s.card
    · have hh := hbest hpos hge
      rw [hsel] at hh
      simpa [selectionScore, Nat.max_eq_right (show 2 ≤ sel.length by omega)] using hh
    · omega

theorem fromBlocks_steps (bs : List (List (Edge (Fin n)))) (hSafe : ∀ b ∈ bs, Scan.Safe b)
    (he : edgeCount bs ≤ n * n) (hb : bs.length ≤ edgeCount bs) :
    (fromBlocks bs).steps ≤ 300 * (n + 1) ^ 3 := by
  let starts := List.finRange n
  let cap := edgeCount bs + 1
  let run := scanStarts cap bs starts none
  have hstarts : starts.length ≤ n := by simp [starts]
  have hrun : run.steps ≤ 228 * (n + 1) ^ 3 :=
    SweepCost.scanStarts_steps_cubic bs starts none hstarts he hb
  have hfinish : (finish starts run.out).steps ≤ 8 * edgeCount bs + 16 := by
    cases hsel : run.out with
    | none => simp [finish]
    | some sel =>
      obtain ⟨es, hp, _, _, _, hl⟩ := saved_path bs hSafe starts sel hsel
      simp [finish, hp]
      omega
  have hsquare : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
    simp [Nat.pow_succ, Nat.add_mul, Nat.mul_add]
    omega
  have hpoly : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
    rw [show (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) from rfl]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change 12 * (bs.length + edgeCount bs + n + 1) +
    (run.steps + (finish starts run.out).steps) ≤ _
  omega

end ConvexLean.Solve
