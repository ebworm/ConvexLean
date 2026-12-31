import ConvexLean.ExposureWitness
import ConvexLean.OrdinaryCutSolver
import ConvexLean.EmptyTriangleDualRanks

namespace ConvexLean.ExposedSubsets

open Cost (Counted)
open EmptyTriangleDualRanks (IntegerData)

noncomputable section

variable {n : Nat} {P : Input n}

def integerPoint (a : Int × Int) : Point := ((a.1 : ℝ),(a.2 : ℝ))

private theorem reads (d : IntegerData P) (i : Fin n) :
    (d.x i : ℝ) = (P.pt i).1 ∧ (d.y i : ℝ) = (P.pt i).2 :=
  ⟨congrArg Prod.fst (d.represents i),congrArg Prod.snd (d.represents i)⟩

def solveIntegerExposed (d : IntegerData P) : Counted (List (Fin n)) :=
  OrdinaryCutSolver.runInteger P d.x d.y (reads d)

theorem solveIntegerExposed_optimal (d : IntegerData P) : Optimal P (solveIntegerExposed d).out :=
  OrdinaryCutSolver.runInteger_optimal P d.x d.y (reads d)

def integerDirectionAtHead (d : IntegerData P) (p : Fin n) : List (Fin n) → Int × Int
  | [] => (1,0)
  | [q] => (d.x p-d.x q,d.y p-d.y q)
  | q :: r :: rest =>
    let prev := (r :: rest).getLast?.getD q
    (d.y q-d.y prev,d.x prev-d.x q)

theorem integerDirectionAtHead_ref (d : IntegerData P) (p : Fin n) (tail : List (Fin n)) :
    integerPoint (integerDirectionAtHead d p tail) = directionAtHead P p tail := by
  cases tail with
  | nil => norm_num [integerDirectionAtHead,directionAtHead,integerPoint]
  | cons q tail =>
    cases tail with
    | nil =>
      simp only [integerDirectionAtHead,directionAtHead,integerPoint,Int.cast_sub]
      rw [← d.represents p,← d.represents q]
      rfl
    | cons r rest =>
      have hq := d.represents q
      have hprev := d.represents ((r :: rest).getLast?.getD q)
      simp only [integerDirectionAtHead,integerPoint,directionAtHead,rightNormal,Int.cast_sub]
      rw [← hq,← hprev]

def integerDirectionAt (d : IntegerData P) (vs : List (Fin n)) (i : Fin vs.length) : Int × Int :=
  integerDirectionAtHead d vs[i.val] (rotateAt vs i).tail

theorem integerDirectionAt_correct (d : IntegerData P) (vs : List (Fin n)) (i : Fin vs.length)
    (h : CCW P vs) (hN : vs.Nodup) :
    Exposes P vs.toFinset vs[i.val] (integerPoint (integerDirectionAt d vs i)) := by
  rw [integerDirectionAt,integerDirectionAtHead_ref]
  exact directionAt_correct vs i h hN

private theorem fold_max_initial (f : Fin n → Nat) (xs : List (Fin n)) (initial : Nat) :
    initial ≤ xs.foldl (fun m i => max m (f i)) initial := by
  induction xs generalizing initial with
  | nil => exact le_refl _
  | cons a rest ih => exact (le_max_left initial (f a)).trans (ih _)

private theorem fold_max_member (f : Fin n → Nat) (xs : List (Fin n)) (a : Fin n)
    (ha : a ∈ xs) (initial : Nat) : f a ≤ xs.foldl (fun m i => max m (f i)) initial := by
  induction xs generalizing initial with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (le_max_right initial (f a)).trans (fold_max_initial f rest _)
    · exact ih ha _

def maximumMagnitude (d : IntegerData P) : Counted Nat :=
  ⟨(List.finRange n).foldl (fun m i => max m (max (d.x i).natAbs (d.y i).natAbs)) 0,28*n+8⟩

theorem maximumMagnitude_bounds (d : IntegerData P) (p : Fin n) :
    |d.x p| ≤ ((maximumMagnitude d).out : Int) ∧ |d.y p| ≤ ((maximumMagnitude d).out : Int) := by
  have hBound := fold_max_member (fun i => max (d.x i).natAbs (d.y i).natAbs)
    (List.finRange n) p (List.mem_finRange p) 0
  constructor
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_max_left (d.x p).natAbs (d.y p).natAbs).trans hBound
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_max_right (d.x p).natAbs (d.y p).natAbs).trans hBound

private theorem squareNorm_le (d : IntegerData P) (p : Fin n) (B : Nat)
    (hx : |d.x p| ≤ (B : Int)) (hy : |d.y p| ≤ (B : Int)) : squareNorm (P.pt p) ≤ 2*(B : ℝ)^2 := by
  have hx' : |(d.x p : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hx
  have hy' : |(d.y p : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hy
  have hxSq := (sq_le_sq₀ (abs_nonneg (d.x p : ℝ)) (by positivity : (0 : ℝ) ≤ B)).mpr hx'
  have hySq := (sq_le_sq₀ (abs_nonneg (d.y p : ℝ)) (by positivity : (0 : ℝ) ≤ B)).mpr hy'
  rw [sq_abs] at hxSq hySq
  rw [← d.represents p]
  simp only [squareNorm]
  linarith

/-- A common integer distance along each reversed exposing ray suffices since
    distinct integer scores differ by at least one. -/
def integerFarthestPoint (B : Nat) (u : Int × Int) : Int × Int :=
  let t : Int := 2*(B : Int)^2+1
  (-t*u.1,-t*u.2)

private theorem score_ref (d : IntegerData P) (u : Int × Int) (q : Fin n) :
    score (integerPoint u) (P.pt q) = ((u.1*d.x q+u.2*d.y q : Int) : ℝ) := by
  rw [← d.represents q]
  simp [score,integerPoint]

theorem integerFarthestPoint_correct (d : IntegerData P) (B : Nat)
    (hB : ∀ q, |d.x q| ≤ (B : Int) ∧ |d.y q| ≤ (B : Int))
    (S : Finset (Fin n)) (p : Fin n) (u : Int × Int)
    (h : Exposes P S p (integerPoint u)) : StrictFarthest P S p (integerPoint (integerFarthestPoint B u)) := by
  intro q hq hNe
  have hGap : 1 ≤ score (integerPoint u) (P.pt p)-score (integerPoint u) (P.pt q) := by
    have hStrict := h q hq hNe
    rw [score_ref,score_ref] at hStrict ⊢
    have hInt : u.1*d.x q+u.2*d.y q < u.1*d.x p+u.2*d.y p := by exact_mod_cast hStrict
    exact_mod_cast (show (1 : Int) ≤ u.1*d.x p+u.2*d.y p-(u.1*d.x q+u.2*d.y q) by omega)
  let t : ℝ := 2*(B : ℝ)^2+1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hLead := mul_le_mul_of_nonneg_left hGap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht)
  have hNorm := squareNorm_le d q B (hB q).1 (hB q).2
  have hpNorm : 0 ≤ squareNorm (P.pt p) := by unfold squareNorm; positivity
  have hRay : integerPoint (integerFarthestPoint B u) = (-t) • integerPoint u := by
    apply Prod.ext <;> simp [integerFarthestPoint,integerPoint,t]
  rw [hRay,← sub_pos,squareDistance_on_ray]
  rw [mul_one] at hLead
  dsimp only [t] at hLead ⊢
  linarith

def selectedIntegerFarthest (d : IntegerData P) : Counted (List (Fin n × (Int × Int))) :=
  let optimum := solveIntegerExposed d
  let B := maximumMagnitude d
  let vs := optimum.out
  let witnesses := (List.finRange vs.length).map fun i =>
    (vs[i.val],integerFarthestPoint B.out (integerDirectionAt d vs i))
  ⟨witnesses,optimum.steps+B.steps+vs.length*(38*vs.length+20)+4⟩

theorem selectedIntegerFarthest_correct (d : IntegerData P) :
    let vs := (solveIntegerExposed d).out
    ((selectedIntegerFarthest d).out.map Prod.fst = vs) ∧
      ∀ p z, (p,z) ∈ (selectedIntegerFarthest d).out →
        integerPoint z ∈ interior (farthestCell P vs.toFinset p) := by
  intro vs
  have h := solveIntegerExposed_optimal d
  constructor
  · simp [selectedIntegerFarthest,List.map_map,Function.comp_def,vs]
  · intro p z hp
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hp
    have hExpose := integerDirectionAt_correct d vs i h.order h.nodup
    have hF := integerFarthestPoint_correct d (maximumMagnitude d).out (maximumMagnitude_bounds d)
      vs.toFinset vs[i.val] (integerDirectionAt d vs i) hExpose
    apply interior_farthestCell_iff.mpr
    exact (congrArg (fun e : Fin n × (Int × Int) => StrictFarthest P vs.toFinset e.1 (integerPoint e.2)) hi).mp hF

theorem selectedIntegerFarthest_maximum (d : IntegerData P) :
    let vs := (selectedIntegerFarthest d).out.map Prod.fst
    AllFarthest P vs.toFinset ∧ ∀ S, AllFarthest P S → S.card ≤ vs.length := by
  dsimp only
  rw [(selectedIntegerFarthest_correct d).1]
  have h := solveIntegerExposed_optimal d
  exact ⟨farthest_of_exposed (exposed_of_ccw h.order h.nodup), fun S hS => h.best S (position_of_farthest hS)⟩

theorem selectedIntegerFarthest_steps (d : IntegerData P) :
    (selectedIntegerFarthest d).steps ≤ (solveIntegerExposed d).steps+28*n+8+n*(38*n+20)+4 := by
  let result := solveIntegerExposed d
  have hN := (solveIntegerExposed_optimal d).nodup
  have hCard := result.out.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hN,Fintype.card_fin] at hCard
  have hMul := Nat.mul_le_mul hCard (Nat.add_le_add_right (Nat.mul_le_mul_left 38 hCard) 20)
  change result.steps+(28*n+8)+result.out.length*(38*result.out.length+20)+4 ≤
    result.steps+28*n+8+n*(38*n+20)+4
  rw [← Nat.add_assoc result.steps]
  exact Nat.add_le_add_right (Nat.add_le_add_left hMul _) _

private theorem coordinate_diff (a b B : Int) (ha : |a| ≤ B) (hb : |b| ≤ B) : |a-b| ≤ 2*B+1 := by
  have hA := abs_le.mp ha
  have hB := abs_le.mp hb
  apply abs_le.mpr
  omega

theorem integerDirectionAtHead_width (d : IntegerData P) (B : Nat)
    (hB : ∀ q, |d.x q| ≤ (B : Int) ∧ |d.y q| ≤ (B : Int)) (p : Fin n) (tail : List (Fin n)) :
    let u := integerDirectionAtHead d p tail
    |u.1| ≤ 2*(B : Int)+1 ∧ |u.2| ≤ 2*(B : Int)+1 := by
  cases tail with
  | nil =>
    simp only [integerDirectionAtHead,abs_one,abs_zero]
    omega
  | cons q tail =>
    cases tail with
    | nil => exact ⟨coordinate_diff _ _ _ (hB p).1 (hB q).1,coordinate_diff _ _ _ (hB p).2 (hB q).2⟩
    | cons r rest =>
      let prev := (r :: rest).getLast?.getD q
      exact ⟨coordinate_diff _ _ _ (hB q).2 (hB prev).2,coordinate_diff _ _ _ (hB prev).1 (hB q).1⟩

theorem selectedIntegerFarthest_width (d : IntegerData P) (p : Fin n) (z : Int × Int)
    (hz : (p,z) ∈ (selectedIntegerFarthest d).out) :
    let B : Int := (maximumMagnitude d).out
    |z.1| ≤ (2*B^2+1)*(2*B+1) ∧ |z.2| ≤ (2*B^2+1)*(2*B+1) := by
  intro B
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hz
  have hEq := (Prod.mk.inj hi).2
  subst z
  let vs := (solveIntegerExposed d).out
  let u := integerDirectionAt d vs i
  have hU := integerDirectionAtHead_width d (maximumMagnitude d).out (maximumMagnitude_bounds d) vs[i.val]
    (rotateAt vs i).tail
  change |u.1| ≤ 2*B+1 ∧ |u.2| ≤ 2*B+1 at hU
  have hPos : 0 ≤ 2*B^2+1 := by positivity
  change |-(2*B^2+1)*u.1| ≤ (2*B^2+1)*(2*B+1) ∧
    |-(2*B^2+1)*u.2| ≤ (2*B^2+1)*(2*B+1)
  simpa only [abs_mul,abs_neg,abs_of_nonneg hPos] using
    And.intro (mul_le_mul_of_nonneg_left hU.1 hPos) (mul_le_mul_of_nonneg_left hU.2 hPos)

end
end ConvexLean.ExposedSubsets
