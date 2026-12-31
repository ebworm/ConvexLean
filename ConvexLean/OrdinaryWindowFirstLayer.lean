import ConvexLean.OrdinaryWindowWidths

/-! Integer first-layer construction on the materialized local slice. -/
noncomputable section
namespace ConvexLean.OrdinaryWindowFirstLayer

open Cost (Counted)
open GeometricWordSize
open WordArithmetic (Fraction)
open ShortWordBridge (PreparedRank)
open StartWindows (Slice inRun)
open OrdinaryWordAgenda (CutMark)
open ChainReplacement (Layer Entry Threshold)

variable {m n : ℕ}

private def cell (d : Coordinates n) (tag : Bool) (origin : Fin m → Fin n) (cut : Fraction)
    (p q : Fin m) : Counted (Option (Entry m)) :=
  let right := compareRun d (.markedX tag none (origin p)) (.markedX tag none (origin q))
  if right.out then
    let step := (Operand.markedSlope tag none (origin p, origin q)).formula.run d.fraction
    if cut.num * step.out.den < step.out.num * cut.den then
      ⟨some ⟨(step.out.value : Threshold), some p⟩, right.steps + step.steps + 20⟩
    else ⟨none, right.steps + step.steps + 20⟩
  else ⟨none, right.steps + 8⟩

private theorem cell_steps (d : Coordinates n) (tag : Bool) (origin : Fin m → Fin n) (cut : Fraction)
    (p q : Fin m) : (cell d tag origin cut p q).steps ≤ 1769500 := by
  have hRight := compareRun_steps d (.markedX tag none (origin p)) (.markedX tag none (origin q))
  have hSlope := (Operand.markedSlope tag none (origin p, origin q)).operationsBound
  unfold cell
  dsimp only
  split
  · split <;> simp only [WordArithmetic.Expr.run_steps] <;> omega
  · change (compareRun d (.markedX tag none (origin p)) (.markedX tag none (origin q))).steps + 8 ≤ _
    omega

def run (d : Coordinates n) (tag : Bool) (origin : Fin m → Fin n)
    (left right : Endpoints n) (start : Fin m) : Counted (Layer m) :=
  let cut := (midpointExpr tag left right).run d.fraction
  ⟨Vector.ofFn fun q => (cell d tag origin cut.out start q).out, cut.steps + 1769500*m+16⟩

theorem run_steps (d : Coordinates n) (tag : Bool) (origin : Fin m → Fin n)
    (left right : Endpoints n) (start : Fin m) :
    (run d tag origin left right start).steps ≤ 100000*(64*m+32) := by
  have hMid : ((midpointExpr tag left right).run d.fraction).steps ≤ 1008 := by
    rw [WordArithmetic.Expr.run_steps]
    cases tag <;> simp [midpointExpr, slopeExpr, basePoint, fixedPoint, shearFactor, WordArithmetic.Expr.operations]
  change ((midpointExpr tag left right).run d.fraction).steps + 1769500*m+16 ≤ _
  omega

theorem run_out (P : Input n) (R : PreparedRank P) (d : Coordinates n) (hd : d.Realizes P) (tag : Bool)
    (W : Slice n) (mark : CutMark n) (p : Fin W.count) :
    (run d tag (fun q => R.origin (W.embed q)) mark.left mark.right p).out =
      ChainReplacement.firstLayer (W.input (inRun R.input tag)) Finset.univ p (mark.decode d tag).slope := by
  let Q := W.input (inRun R.input tag)
  let origin := fun q => R.origin (W.embed q)
  let cut := ((midpointExpr tag mark.left mark.right).run d.fraction).out
  let threshold : Threshold := cut.value
  apply Vector.ext
  intro i hi
  let q : Fin W.count := ⟨i, hi⟩
  have hX (u : Fin W.count) : (Operand.markedX tag none (origin u)).formula.value d = (Q.pt u).1 :=
    congrArg Prod.fst (OrdinaryWordCoverage.windowPoint_word P R d hd tag W u)
  have hRight : (compareRun d (.markedX tag none (origin p)) (.markedX tag none (origin q))).out = true ↔
      (Q.pt p).1 < (Q.pt q).1 := by rw [compareRun_spec, hX, hX]
  let edge := ((Operand.markedSlope tag none (origin p, origin q)).formula.run d.fraction).out
  have hSlope : edge.value = Directions.edgeSlope Q (p,q) := by
    dsimp only [edge]
    rw [WordArithmetic.Expr.run_out]
    exact OrdinaryWordCoverage.windowSlope_word P R d hd tag W p q
  have hCross : cut.num * edge.den < edge.num * cut.den ↔ threshold < ChainReplacement.key Q (p,q) := by
    rw [← Fraction.lt_iff_cross, hSlope] <;> simp [threshold, ChainReplacement.key]
  dsimp only [edge] at hCross
  have hInitial : ChainReplacement.get (ChainReplacement.initial Finset.univ p threshold) p =
      some ⟨threshold, none⟩ := by simp [ChainReplacement.get, ChainReplacement.initial]
  change ChainReplacement.get (run d tag origin mark.left mark.right p).out q =
    ChainReplacement.get (ChainReplacement.firstLayer Q Finset.univ p threshold) q
  simp only [run, ChainReplacement.firstLayer, ChainReplacement.get, Vector.getElem_ofFn]
  change (cell d tag origin cut p q).out = ChainReplacement.candidate Q Finset.univ
    (ChainReplacement.initial Finset.univ p threshold) q p
  by_cases hDir : (Q.pt p).1 < (Q.pt q).1
  · by_cases hLast : threshold < ChainReplacement.key Q (p,q)
    · have hCan : ChainReplacement.candidate Q Finset.univ (ChainReplacement.initial Finset.univ p threshold) q p =
          some ⟨ChainReplacement.key Q (p,q), some p⟩ :=
        (ChainReplacement.candidate_iff _ _ _ _ _ _).mpr ⟨⟨threshold,none⟩, hInitial, Finset.mem_univ _, hDir, hLast, rfl⟩
      simp only [cell, ite_eq_left (hRight.mpr hDir), ite_eq_left (hCross.mpr hLast), hCan]
      exact congrArg (fun x : ℝ => some (⟨(x : Threshold), some p⟩ : Entry W.count)) hSlope
    · simp only [cell, ite_eq_left (hRight.mpr hDir), ite_eq_right (mt hCross.mp hLast)]
      symm
      cases he : ChainReplacement.candidate Q Finset.univ (ChainReplacement.initial Finset.univ p threshold) q p with
      | none => rfl
      | some entry =>
        obtain ⟨old, hOld, _, _, hLast', _⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp he
        have hOldEntry := Option.some.inj (hInitial.symm.trans hOld)
        subst old
        exact (hLast hLast').elim
  · simp only [cell, ite_eq_right (mt hRight.mp hDir)]
    symm
    cases he : ChainReplacement.candidate Q Finset.univ (ChainReplacement.initial Finset.univ p threshold) q p with
    | none => rfl
    | some entry =>
      obtain ⟨_, _, _, hDirection, _, _⟩ := (ChainReplacement.candidate_iff _ _ _ _ _ _).mp he
      exact (hDir hDirection).elim

end ConvexLean.OrdinaryWindowFirstLayer
