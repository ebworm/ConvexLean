import ConvexLean.ShortLayers
import ConvexLean.ShortMarkGeometry

/-! The short-word single-mark tester. Its two dynamic tables are built
once each and reused to select and reconstruct the opposite endpoint. -/

noncomputable section

namespace ConvexLean.ShortMark

open Cost (Counted)
open PackedCounts (Mark)
open ChainReplacement (Layer)
open ShortLayers (Reaches IsLast)

variable {n : Nat}

structure Candidate (n : Nat) where
  endpoint : Fin n
  lowerLength : Nat
  upperLength : Nat

def Candidate.size (c : Candidate n) : Nat := c.lowerLength + c.upperLength

def candidate (p q : Fin n) (limit : Nat) (lower upper : List (Layer n)) :
    Counted (Option (Candidate n)) :=
  if q = p then ⟨none, 4⟩
  else
    let l := ShortLayers.lastReachable q limit lower
    let u := ShortLayers.lastReachable q limit upper
    let found := do
      let left ← l.out
      let right ← u.out
      if 3 ≤ left + right then some ⟨q, left, right⟩ else none
    ⟨found, l.steps + u.steps + 20⟩

def ValidCandidate (P Q : Input n) (p : Fin n) (limit : Nat) (c : Candidate n) : Prop :=
  c.endpoint ≠ p ∧ 3 ≤ c.size ∧ c.lowerLength ≤ limit ∧ c.upperLength ≤ limit ∧
    Reaches P p c.endpoint c.lowerLength ∧ Reaches Q p c.endpoint c.upperLength

theorem candidate_valid (P Q : Input n) (p q : Fin n) (limit : Nat) (c : Candidate n)
    (hc : (candidate p q limit (ShortLayers.layers P p limit).out
      (ShortLayers.layers Q p limit).out).out = some c) :
    ValidCandidate P Q p limit c := by
  have hL := ShortLayers.lastReachable_spec P p q limit
  have hR := ShortLayers.lastReachable_spec Q p q limit
  by_cases hn : q = p
  · simp [candidate, hn] at hc
  · let a := ShortLayers.lastReachable q limit (ShortLayers.layers P p limit).out
    let b := ShortLayers.lastReachable q limit (ShortLayers.layers Q p limit).out
    change IsLast P p q limit a.out at hL
    change IsLast Q p q limit b.out at hR
    simp only [candidate, ite_eq_right hn] at hc
    change (do
      let x ← a.out
      let y ← b.out
      if 3 ≤ x + y then some ⟨q, x, y⟩ else none) = some c at hc
    cases ha : a.out with
    | none => simp [ha] at hc
    | some x =>
      cases hb : b.out with
      | none => simp [ha, hb] at hc
      | some y =>
        by_cases hs : 3 ≤ x + y
        · have he : (⟨q, x, y⟩ : Candidate n) = c := by simpa [ha, hb, hs] using hc
          subst c
          rw [ha] at hL
          rw [hb] at hR
          exact ⟨hn, hs, hL.1, hR.1, hL.2.1, hR.2.1⟩
        · simp [ha, hb, hs] at hc

theorem candidate_covers (P Q : Input n) (p q : Fin n) (limit lower upper : Nat) (hne : q ≠ p)
    (hL : lower ≤ limit) (hU : upper ≤ limit) (hReachL : Reaches P p q lower)
    (hReachU : Reaches Q p q upper) (hsize : 3 ≤ lower + upper) :
    ∃ c, (candidate p q limit (ShortLayers.layers P p limit).out
      (ShortLayers.layers Q p limit).out).out = some c ∧ lower + upper ≤ c.size := by
  let a := ShortLayers.lastReachable q limit (ShortLayers.layers P p limit).out
  let b := ShortLayers.lastReachable q limit (ShortLayers.layers Q p limit).out
  have ha : IsLast P p q limit a.out := ShortLayers.lastReachable_spec P p q limit
  have hb : IsLast Q p q limit b.out := ShortLayers.lastReachable_spec Q p q limit
  cases hx : a.out with
  | none =>
    rw [hx] at ha
    exact (ha lower hL hReachL).elim
  | some x =>
    cases hy : b.out with
    | none =>
      rw [hy] at hb
      exact (hb upper hU hReachU).elim
    | some y =>
      rw [hx] at ha
      rw [hy] at hb
      have hs := Nat.add_le_add (ha.2.2 lower hL hReachL) (hb.2.2 upper hU hReachU)
      refine ⟨⟨q, x, y⟩, ?_, hs⟩
      simp only [candidate, ite_eq_right hne]
      change (do
        let x ← a.out
        let y ← b.out
        if 3 ≤ x + y then some (⟨q, x, y⟩ : Candidate n) else none) =
          some (⟨q, x, y⟩ : Candidate n)
      simp [hx, hy, hsize.trans hs]

def score (answer : Option (Candidate n)) : Nat := (answer.map Candidate.size).getD 0

def best (p : Fin n) (limit : Nat) (lower upper : List (Layer n)) :
    List (Fin n) → Counted (Option (Candidate n))
  | [] => ⟨none, 4⟩
  | q :: rest =>
    let here := candidate p q limit lower upper
    let others := best p limit lower upper rest
    ⟨(if score others.out ≤ score here.out then here.out else others.out), here.steps + others.steps + 8⟩

theorem best_from (p : Fin n) (limit : Nat) (lower upper : List (Layer n)) (qs : List (Fin n))
    {c : Candidate n} (hc : (best p limit lower upper qs).out = some c) :
    ∃ q ∈ qs, (candidate p q limit lower upper).out = some c := by
  induction qs with
  | nil => simp [best] at hc
  | cons q qs ih =>
    simp only [best] at hc
    split at hc
    · exact ⟨q, List.mem_cons_self .., hc⟩
    · obtain ⟨s, hs, he⟩ := ih hc
      exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

theorem best_dominates (p : Fin n) (limit : Nat) (lower upper : List (Layer n))
    (qs : List (Fin n)) (q : Fin n) (hq : q ∈ qs) :
    score (candidate p q limit lower upper).out ≤ score (best p limit lower upper qs).out := by
  induction qs with
  | nil => simp at hq
  | cons a as ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · simp only [best]
      split
      · exact le_rfl
      · exact (Nat.le_of_lt (Nat.lt_of_not_ge ‹¬ _›))
    · have hs := ih hq
      simp only [best]
      split
      · exact hs.trans ‹_ ≤ _›
      · exact hs

theorem candidate_steps (p q : Fin n) (limit : Nat) (lower upper : List (Layer n)) :
    (candidate p q limit lower upper).steps ≤ 8 * lower.length + 8 * upper.length + 28 := by
  by_cases hn : q = p
  · simp only [candidate, ite_eq_left hn]
    omega
  · have hL := ShortLayers.lastReachable_steps q limit lower
    have hR := ShortLayers.lastReachable_steps q limit upper
    simp only [candidate, ite_eq_right hn]
    omega

theorem best_steps (p : Fin n) (limit : Nat) (lower upper : List (Layer n)) (qs : List (Fin n)) :
    (best p limit lower upper qs).steps ≤ (8 * lower.length + 8 * upper.length + 36) * qs.length + 4 := by
  induction qs with
  | nil => simp [best]
  | cons q qs ih =>
    have hh := candidate_steps p q limit lower upper
    simp only [best, List.length_cons, Nat.mul_succ]
    omega

def run (P : Input n) (mark : Mark n) (U : Nat) : Counted (Option (List (Fin n))) :=
  let p := mark.point
  let limit := 2 * U
  let lower := ShortLayers.layers (mark.frame P) p limit
  let upper := ShortLayers.layers (reflected (mark.frame P)) p limit
  let choice := best p limit lower.out upper.out (List.finRange n)
  let setup := lower.steps + upper.steps + choice.steps + 8 * n + 24
  match choice.out with
  | none => ⟨none, setup⟩
  | some c =>
    let l := ShortLayers.recover p c.endpoint limit c.lowerLength lower.out
    let u := ShortLayers.recover p c.endpoint limit c.upperLength upper.out
    match l.out, u.out with
    | some xs, some ys =>
      ⟨some (join p c.endpoint xs ys), setup + l.steps + u.steps + 24 * (xs.length + ys.length) + 16⟩
    | _, _ => ⟨none, setup + l.steps + u.steps + 16⟩

def Optimal (P : Input n) (mark : Mark n) : Option (List (Fin n)) → Prop
  | none => ∀ s, mark.Accepts P s → s.card < 3
  | some vertices => 3 ≤ vertices.length ∧ vertices.Nodup ∧ CCW P vertices ∧
    mark.Accepts P vertices.toFinset ∧ ∀ s, mark.Accepts P s → s.card ≤ vertices.length

theorem run_optimal (P : Input n) (mark : Mark n) (U : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (hvalid : mark.Valid P)
    (hU : ChainBound P U) :
    Optimal P mark (run P mark U).out := by
  let p := mark.point
  let Q := mark.frame P
  let R := reflected Q
  let limit := 2 * U
  let univ := List.finRange n
  let lower := ShortLayers.layers Q p limit
  let upper := ShortLayers.layers R p limit
  let choice := best p limit lower.out upper.out univ
  have hQ : Function.Injective fun i => (Q.pt i).1 := frame_x_injective P mark hx hvalid
  have hR : Function.Injective fun i => (R.pt i).1 := hQ
  have hBound (s : Finset (Fin n)) (hs : mark.Accepts P s) (h₃ : 3 ≤ s.card) :
      s.card ≤ score choice.out := by
    obtain ⟨q, hq, es, fs, he, hf, hCard⟩ := accepts_pair P mark hx hvalid s hs h₃
    have hle : es.length ≤ limit :=
      feasible_length_le P Q hx hU (fun s h => (frame_position_iff P mark s).mp h) he
    have hlf : fs.length ≤ limit :=
      feasible_length_le P R hx hU (fun s h => (frame_position_iff P mark s).mp
        ((reflected_position_iff Q s).mp h)) hf
    have hreachL := (ShortLayers.reaches_iff Q p q es.length hQ).mpr ⟨es, rfl, he⟩
    have hreachU := (ShortLayers.reaches_iff R p q fs.length hR).mpr ⟨fs, rfl, hf⟩
    obtain ⟨c, hc, hsum⟩ :=
      candidate_covers Q R p q limit es.length fs.length hq hle hlf hreachL hreachU (hCard ▸ h₃)
    have hd := best_dominates p limit lower.out upper.out univ q (List.mem_finRange q)
    change (candidate p q limit lower.out upper.out).out = some c at hc
    rw [hc] at hd
    exact (hCard ▸ hsum).trans hd
  have hchoiceNorm :
      (best mark.point (2 * U) (ShortLayers.layers (mark.frame P) mark.point (2 * U)).out
        (ShortLayers.layers (reflected (mark.frame P)) mark.point (2 * U)).out (List.finRange n)).out =
        choice.out := rfl
  cases hChoice : choice.out with
  | none =>
    simp only [run, hchoiceNorm, hChoice]
    intro s hs
    by_contra! hsize
    have hd := hBound s hs hsize
    rw [hChoice] at hd
    change s.card ≤ 0 at hd
    omega
  | some c =>
    obtain ⟨q, _, hc⟩ := best_from p limit lower.out upper.out univ hChoice
    obtain ⟨hne, hSize, hLenL, hLenU, hrL, hrU⟩ := candidate_valid Q R p q limit c hc
    obtain ⟨es, he, hle, hfe⟩ := ShortLayers.recover_spec Q p c.endpoint hQ hLenL hrL
    obtain ⟨fs, hf, hlf, hff⟩ := ShortLayers.recover_spec R p c.endpoint hR hLenU hrU
    have hs : 3 ≤ es.length + fs.length := by rw [hle, hlf]; exact hSize
    obtain ⟨hlen, hn, hccw, hAccept⟩ := join_sound P mark c.endpoint hne hfe hff hs
    have he' : (ShortLayers.recover mark.point c.endpoint (2 * U) c.lowerLength
        (ShortLayers.layers (mark.frame P) mark.point (2 * U)).out).out = some es := he
    have hf' : (ShortLayers.recover mark.point c.endpoint (2 * U) c.upperLength
        (ShortLayers.layers (reflected (mark.frame P)) mark.point (2 * U)).out).out = some fs := hf
    simp only [run, hchoiceNorm, hChoice, he', hf']
    refine ⟨hlen.symm ▸ hs, hn, hccw, hAccept, ?_⟩
    intro s hAcceptS
    by_cases hSizeS : 3 ≤ s.card
    · have hd := hBound s hAcceptS hSizeS
      rw [hChoice] at hd
      rw [hlen, hle, hlf]
      exact hd
    · omega

theorem run_steps (P : Input n) (mark : Mark n) (U : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (hvalid : mark.Valid P) :
    (run P mark U).steps ≤ 10000 * (((n + 1) * ((n + 1).log2 + 1)) * (U + 1)) := by
  let p := mark.point
  let Q := mark.frame P
  let R := reflected Q
  let limit := 2 * U
  let lower := ShortLayers.layers Q p limit
  let upper := ShortLayers.layers R p limit
  let choice := best p limit lower.out upper.out (List.finRange n)
  let factor := (n + 1) * ((n + 1).log2 + 1)
  let mass := factor * (U + 1)
  have hp : 0 < factor := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hnFactor : n + 1 ≤ factor := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hnm : n + 1 ≤ mass := hnFactor.trans (Nat.le_mul_of_pos_right factor (Nat.succ_pos U))
  have hUm : U + 1 ≤ mass := Nat.le_mul_of_pos_left _ hp
  have hfU : factor * U ≤ mass := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hnScan : n * (2 * U + 1) ≤ 2 * mass := by
    have hnF : n ≤ factor := (Nat.le_succ _).trans hnFactor
    calc
      _ ≤ factor * (2 * (U + 1)) := Nat.mul_le_mul hnF (by omega)
      _ = _ := by dsimp [mass]; ring
  have hLayer (S : Input n) (hS : Function.Injective fun i => (S.pt i).1) :
      (ShortLayers.layers S p limit).steps ≤ 4244 * mass := by
    have hs := ShortLayers.layers_steps S p limit hS
    rw [Nat.mul_assoc 2100] at hs
    change _ ≤ (2100 * factor + 12) * (2 * U) + 20 * n + 20 at hs
    rw [show (2100 * factor + 12) * (2 * U) + 20 * n + 20 =
      4200 * (factor * U) + 24 * U + 20 * (n + 1) by ring] at hs
    omega
  have hQ : Function.Injective fun i => (Q.pt i).1 := frame_x_injective P mark hx hvalid
  have hR : Function.Injective fun i => (R.pt i).1 := hQ
  have hLower : lower.steps ≤ 4244 * mass := hLayer Q hQ
  have hUpper : upper.steps ≤ 4244 * mass := hLayer R hR
  have hchoice : choice.steps ≤ 72 * mass := by
    have hs := best_steps p limit lower.out upper.out (List.finRange n)
    change choice.steps ≤ (8 * lower.out.length + 8 * upper.out.length + 36) *
      (List.finRange n).length + 4 at hs
    have hl : lower.out.length = 2 * U + 1 := ShortLayers.layers_length Q p limit
    have hu : upper.out.length = 2 * U + 1 := ShortLayers.layers_length R p limit
    rw [hl, hu, List.length_finRange,
      show (8 * (2 * U + 1) + 8 * (2 * U + 1) + 36) * n =
        16 * (n * (2 * U + 1)) + 36 * n by ring] at hs
    omega
  have hchoiceNorm :
      (best mark.point (2 * U) (ShortLayers.layers (mark.frame P) mark.point (2 * U)).out
        (ShortLayers.layers (reflected (mark.frame P)) mark.point (2 * U)).out (List.finRange n)).out =
        choice.out := rfl
  change (run P mark U).steps ≤ 10000 * mass
  cases hChoice : choice.out with
  | none =>
    simp only [run, hchoiceNorm, hChoice]
    change lower.steps + upper.steps + choice.steps + 8 * n + 24 ≤ _
    omega
  | some c =>
    obtain ⟨q, _, hc⟩ := best_from p limit lower.out upper.out (List.finRange n) hChoice
    obtain ⟨_, _, hLenL, hLenU, hrL, hrU⟩ := candidate_valid Q R p q limit c hc
    let lo := ShortLayers.recover p c.endpoint limit c.lowerLength lower.out
    let up := ShortLayers.recover p c.endpoint limit c.upperLength upper.out
    obtain ⟨es, he, hle, _⟩ := ShortLayers.recover_spec Q p c.endpoint hQ hLenL hrL
    obtain ⟨fs, hf, hlf, _⟩ := ShortLayers.recover_spec R p c.endpoint hR hLenU hrU
    have hlo := ShortLayers.recover_steps p c.endpoint limit c.lowerLength lower.out
    have hup := ShortLayers.recover_steps p c.endpoint limit c.upperLength upper.out
    change lo.steps ≤ 4 * (2 * U) + 12 * (lower.out.length + 1) + 8 at hlo
    change up.steps ≤ 4 * (2 * U) + 12 * (upper.out.length + 1) + 8 at hup
    have hl : lower.out.length = 2 * U + 1 := ShortLayers.layers_length Q p limit
    have hu : upper.out.length = 2 * U + 1 := ShortLayers.layers_length R p limit
    rw [hl] at hlo
    rw [hu] at hup
    have he' : (ShortLayers.recover mark.point c.endpoint (2 * U) c.lowerLength
        (ShortLayers.layers (mark.frame P) mark.point (2 * U)).out).out = some es := he
    have hf' : (ShortLayers.recover mark.point c.endpoint (2 * U) c.upperLength
        (ShortLayers.layers (reflected (mark.frame P)) mark.point (2 * U)).out).out = some fs := hf
    simp only [run, hchoiceNorm, hChoice, he', hf']
    change lower.steps + upper.steps + choice.steps + 8 * n + 24 + lo.steps + up.steps +
      24 * (es.length + fs.length) + 16 ≤ _
    change c.lowerLength ≤ 2 * U at hLenL
    change c.upperLength ≤ 2 * U at hLenU
    omega

theorem run_steps_paper (P : Input n) (mark : Mark n) (U b : Nat)
    (hx : Function.Injective fun i => (P.pt i).1) (hvalid : mark.Valid P)
    (hU : 0 < U) (hb : 0 < b) (hlog : 2 * n ≤ 2 ^ b) :
    (run P mark U).steps ≤ 80000 * (n * U * b) := by
  have hn := mark.point.isLt
  have hlog' : (n + 1).log2 < b + 1 := (Nat.log2_lt (Nat.succ_ne_zero _)).mpr (by
    rw [Nat.pow_succ]
    have hpow := Nat.two_pow_pos b
    omega)
  calc
    _ ≤ 10000 * (((n + 1) * ((n + 1).log2 + 1)) * (U + 1)) := run_steps P mark U hx hvalid
    _ ≤ 10000 * (((2 * n) * (2 * b)) * (2 * U)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    _ = _ := by ring

end ConvexLean.ShortMark
