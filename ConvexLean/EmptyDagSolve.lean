import ConvexLean.EmptySolve
import ConvexLean.DagLongest

/-! Turning an anchored terrain-clique representation into a counted
longest-path search and a geometric witness. -/

namespace ConvexLean.EmptyDagSolve

open Cost (Counted)
open PathRepresentation (Walk)
open Projection

variable {n : ℕ} {P : Input n} {p : Fin n}

structure AnchorDAG (P : Input n) (p : Fin n) where
  size : ℕ
  dag : DagDP.Indexed size
  source : Fin size
  target : Fin size
  emit : Fin size → Option (RightVertex P p)
  language : ∀ qs : List (RightVertex P p),
    (∃ nodes, Walk dag.Arc source target nodes ∧ (source :: nodes).filterMap emit = qs) ↔
      2 ≤ qs.length ∧ TerrainClique qs

noncomputable def AnchorDAG.weight (A : AnchorDAG P p) (u : Fin A.size) : ℝ :=
  if (A.emit u).isSome then 1 else 0

theorem AnchorDAG.weight_sum (A : AnchorDAG P p) (nodes : List (Fin A.size)) :
    (nodes.map A.weight).sum = ((nodes.filterMap A.emit).length : ℝ) := by
  induction nodes with
  | nil => simp
  | cons a as ih =>
    cases he : A.emit a <;> simp [AnchorDAG.weight, he, ih, Nat.cast_succ, add_comm]

private theorem AnchorDAG.path_length_le (A : AnchorDAG P p) {nodes : List (Fin A.size)}
    (h : Walk A.dag.Arc A.source A.target nodes) : (A.source :: nodes).length ≤ A.size := by
  have hN := h.nodup_of_rank Fin.val (fun {_ _} he => A.dag.advances he)
  have hSize := (A.source :: nodes).toFinset.card_le_univ
  rwa [List.toFinset_card_of_nodup hN, Fintype.card_fin] at hSize

noncomputable def solveAt (A : AnchorDAG P p) : Counted (Option (List (Fin n))) :=
  let best := A.dag.runLongest A.weight A.target A.source
  match best.out with
  | none => ⟨none, best.steps + 4⟩
  | some nodes =>
    let qs := (A.source :: nodes).filterMap A.emit
    ⟨some (p :: indices qs), best.steps + 8 * (A.source :: nodes).length + 6⟩

theorem solveAt_correct (A : AnchorDAG P p) (hGP : GeneralPosition P) :
    match (solveAt A).out with
    | none => ¬ ∃ qs : List (RightVertex P p), 2 ≤ qs.length ∧ TerrainClique qs
    | some vs => vs.Nodup ∧ CCW P vs ∧ InEmptyConvexPosition P vs.toFinset ∧
        ∀ qs : List (RightVertex P p), 2 ≤ qs.length → TerrainClique qs → qs.length + 1 ≤ vs.length := by
  have h := A.dag.runLongest_correct A.weight A.target A.source
  cases he : (A.dag.runLongest A.weight A.target A.source).out with
  | none =>
    rw [he] at h
    simp only [solveAt, he]
    rintro ⟨qs, hLen, hC⟩
    obtain ⟨nodes, hPath, -⟩ := (A.language qs).mpr ⟨hLen, hC⟩
    exact h ⟨nodes, hPath⟩
  | some nodes =>
    rw [he] at h
    obtain ⟨hPath, hMax⟩ := h
    let qs := (A.source :: nodes).filterMap A.emit
    obtain ⟨hLen, hC⟩ := (A.language qs).mp ⟨nodes, hPath, rfl⟩
    have hAng := clique_angular hC
    have ⟨hCcw, hConvex⟩ := (emptyAnchoredPolygon_iff_clique hGP hAng hLen).mpr hC
    simp only [solveAt, he]
    change (p :: indices qs).Nodup ∧ CCW P (p :: indices qs) ∧ InEmptyConvexPosition P (p :: indices qs).toFinset ∧ _
    refine ⟨anchored_nodup_of_angular hAng, hCcw, hConvex, ?_⟩
    intro ws hLenWs hCW
    obtain ⟨ns, hNs, hRead⟩ := (A.language ws).mpr ⟨hLenWs, hCW⟩
    have hW := hMax ns hNs
    rw [A.weight_sum, A.weight_sum, hRead] at hW
    have hL : ws.length ≤ qs.length := by exact_mod_cast hW
    simpa only [List.length_cons, List.length_map] using Nat.succ_le_succ hL

theorem solveAt_steps (A : AnchorDAG P p) : (solveAt A).steps ≤ 30 * A.size + 12 * A.dag.arcCount + 13 := by
  have hc := A.dag.runLongest_steps A.weight A.target A.source
  have ht := A.dag.runLongest_correct A.weight A.target A.source
  cases he : (A.dag.runLongest A.weight A.target A.source).out with
  | none => simp only [solveAt, he]; omega
  | some nodes =>
    rw [he] at ht
    have hL := A.path_length_le ht.1
    simp only [solveAt, he]
    omega

noncomputable def fromPreparer (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (p : Fin n) :
    Counted (Option (List (Fin n))) :=
  let input := prepare p
  let answer := solveAt input.out
  ⟨answer.out, input.steps + answer.steps⟩

noncomputable def scanAnchors (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (base : List (Fin n)) :
    List (Fin n) → Counted (List (Fin n))
  | [] => ⟨base, 2⟩
  | p :: ps =>
    let rest := scanAnchors prepare base ps
    let here := fromPreparer prepare p
    match here.out with
    | none => ⟨rest.out, rest.steps + here.steps + 4⟩
    | some current =>
      ⟨if current.length ≤ rest.out.length then rest.out else current,
        rest.steps + here.steps + current.length + rest.out.length + 6⟩

structure ScanSpec (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (base : List (Fin n))
    (order : List (Fin n)) (out : List (Fin n)) : Prop where
  produced : out = base ∨ ∃ p ∈ order, (fromPreparer prepare p).out = some out
  base_le : base.length ≤ out.length
  dominates : ∀ p ∈ order, ∀ vs, (fromPreparer prepare p).out = some vs → vs.length ≤ out.length

theorem scan_anchors_spec (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (base : List (Fin n))
    (order : List (Fin n)) : ScanSpec prepare base order (scanAnchors prepare base order).out := by
  induction order with
  | nil => exact ⟨Or.inl rfl, le_rfl, by simp⟩
  | cons p ps ih =>
    let rest := scanAnchors prepare base ps
    have hProd : rest.out = base ∨ ∃ q ∈ p :: ps, (fromPreparer prepare q).out = some rest.out := by
      rcases ih.produced with he | ⟨q, hq, hCur⟩
      · exact Or.inl he
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hCur⟩
    cases he : (fromPreparer prepare p).out with
    | none =>
      simp only [scanAnchors, he]
      refine ⟨hProd, ih.base_le, ?_⟩
      intro q hq vs hv
      rcases List.mem_cons.mp hq with rfl | ht
      · rw [he] at hv; cases hv
      · exact ih.dominates q ht vs hv
    | some current =>
      simp only [scanAnchors, he]
      by_cases hLe : current.length ≤ rest.out.length
      · rw [if_pos hLe]
        refine ⟨hProd, ih.base_le, ?_⟩
        intro q hq vs hv
        rcases List.mem_cons.mp hq with rfl | ht
        · cases Option.some.inj (he.symm.trans hv)
          exact hLe
        · exact ih.dominates q ht _ hv
      · rw [if_neg hLe]
        have hUpper := Nat.le_of_lt (Nat.lt_of_not_ge hLe)
        refine ⟨Or.inr ⟨p, List.mem_cons_self, he⟩, ih.base_le.trans hUpper, ?_⟩
        intro q hq vs hv
        rcases List.mem_cons.mp hq with rfl | ht
        · cases Option.some.inj (he.symm.trans hv)
          exact le_rfl
        · exact (ih.dominates q ht _ hv).trans hUpper

noncomputable def solve (P : Input n) (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) :
    Counted (List (Fin n)) := scanAnchors prepare ((List.finRange n).take 2) (List.finRange n)

theorem solve_optimal (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) : EmptyOptimal P (solve P prepare).out := by
  let Q := sheared P
  let base := (List.finRange n).take 2
  have hGQ : GeneralPosition Q := (generalPosition_sheared_iff P).mpr hGP
  obtain ⟨hProd, hBase, hMax⟩ := scan_anchors_spec prepare base (List.finRange n)
  let vs := (solve P prepare).out
  have hBaseLen : base.length = min 2 n := by simp [base]
  have hValid : vs.Nodup ∧ CCW P vs ∧ InEmptyConvexPosition P vs.toFinset := by
    rcases hProd with hSmall | ⟨p, _, hp⟩
    · change vs = base at hSmall
      rw [hSmall]
      have hn : base.Nodup := (List.nodup_finRange n).sublist (List.take_sublist ..)
      have hL : base.length ≤ 2 := hBaseLen ▸ Nat.min_le_left 2 n
      exact ⟨hn, Solve.short_order P base hL, Solve.short_position P base hn hL,
        EmptySolve.empty_hull_short P base hn hL⟩
    · have hGood := solveAt_correct (prepare p).out hGQ
      change (solveAt (prepare p).out).out = some vs at hp
      rw [hp] at hGood
      exact ⟨hGood.1, (ccw_sheared_iff P _).mp hGood.2.1, (emptyPosition_sheared_iff P _).mp hGood.2.2.1⟩
  refine ⟨hValid.1, hValid.2.1, hValid.2.2, ?_⟩
  intro S hS
  by_cases hSmall : S.card ≤ 2
  · have hn : S.card ≤ n := by simpa using S.card_le_univ
    have hN : S.card ≤ base.length := hBaseLen ▸ Nat.le_min.mpr ⟨hSmall, hn⟩
    exact hN.trans hBase
  · obtain ⟨p, qs, hClique, hLen, _, hCard⟩ := empty_subset_clique Q (sheared_x_injective P) hGQ S
      ((emptyPosition_sheared_iff P S).mpr hS) (by omega)
    have hs := solveAt_correct (prepare p).out hGQ
    cases he : (solveAt (prepare p).out).out with
    | none => simp only [he] at hs; exact (hs ⟨qs, hLen, hClique⟩).elim
    | some w =>
      simp only [he] at hs
      have hLe := hs.2.2.2 qs hLen hClique
      have hUpper := hMax p (List.mem_finRange p) w he
      have hCard' : qs.length + 1 = S.card := by simpa using hCard
      exact hCard' ▸ (hLe.trans hUpper)

private theorem fromPreparer_len (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (p : Fin n) {vs : List (Fin n)}
    (h : (fromPreparer prepare p).out = some vs) : vs.length ≤ n := by
  have hw := solveAt_correct (prepare p).out hGP
  change (solveAt (prepare p).out).out = some vs at h
  rw [h] at hw
  have hc := vs.toFinset.card_le_univ
  simpa [List.toFinset_card_of_nodup hw.1] using hc

theorem scanAnchors_steps (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG P p)) (base order : List (Fin n))
    (hBase : base.length ≤ n) :
    (scanAnchors prepare base order).steps ≤
      ((order.map fun p => (prepare p).steps + 30 * (prepare p).out.size +
        12 * (prepare p).out.dag.arcCount + 2 * n + 19).sum + 2) := by
  induction order with
  | nil => simp [scanAnchors]
  | cons p ps ih =>
    have hHere := solveAt_steps (prepare p).out
    have hRest : (scanAnchors prepare base ps).out.length ≤ n := by
      rcases (scan_anchors_spec prepare base ps).produced with h | ⟨a, _, ha⟩
      · rwa [h]
      · exact fromPreparer_len hGP prepare a ha
    cases he : (fromPreparer prepare p).out with
    | none =>
      simp only [scanAnchors, he, List.map_cons, List.sum_cons]
      change (scanAnchors prepare base ps).steps +
        ((prepare p).steps + (solveAt (prepare p).out).steps) + 4 ≤ _
      omega
    | some vs =>
      have hLen := fromPreparer_len hGP prepare p he
      simp only [scanAnchors, he, List.map_cons, List.sum_cons]
      change (scanAnchors prepare base ps).steps +
        ((prepare p).steps + (solveAt (prepare p).out).steps) + vs.length +
        (scanAnchors prepare base ps).out.length + 6 ≤ _
      omega

theorem solve_steps (P : Input n) (hGP : GeneralPosition P)
    (prepare : (p : Fin n) → Counted (AnchorDAG (sheared P) p)) :
    (solve P prepare).steps ≤
      ((List.finRange n).map fun p => (prepare p).steps + 30 * (prepare p).out.size +
        12 * (prepare p).out.dag.arcCount + 2 * n + 19).sum + 2 := by
  refine scanAnchors_steps ((generalPosition_sheared_iff P).mpr hGP) prepare _ _ ?_
  simp

end ConvexLean.EmptyDagSolve
