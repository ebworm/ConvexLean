import ConvexLean.IntegerExposureWitness
import ConvexLean.EnvelopeWindows
import ConvexLean.WordArithmetic

namespace ConvexLean.ExposedSubsets

open Cost (Counted)
open EmptyTriangleDualRanks (IntegerData)
open WordArithmetic (Fraction)

noncomputable section

variable {n : Nat} {P : Input n}

structure IntegerWindow where
  lower : Option Fraction
  upper : Option Fraction
  possible : Bool

namespace IntegerWindow

def decode (W : IntegerWindow) : Window := ⟨W.lower.map Fraction.value,W.upper.map Fraction.value,W.possible⟩

def full : IntegerWindow := ⟨none,none,true⟩

def higher (a b : Fraction) : Fraction :=
  if a.num*b.den < b.num*a.den then b else a

def lowerValue (a b : Fraction) : Fraction :=
  if b.num*a.den < a.num*b.den then b else a

private theorem higher_value (a b : Fraction) : (higher a b).value = max a.value b.value := by
  by_cases h : a.value < b.value
  · rw [higher,ite_eq_left ((Fraction.lt_iff_cross a b).mp h),max_eq_right h.le]
  · rw [higher,ite_eq_right (fun hh => h ((Fraction.lt_iff_cross a b).mpr hh)),max_eq_left (le_of_not_gt h)]

private theorem lower_value (a b : Fraction) : (lowerValue a b).value = min a.value b.value := by
  by_cases h : b.value < a.value
  · rw [lowerValue,ite_eq_left ((Fraction.lt_iff_cross b a).mp h),min_eq_right h.le]
  · rw [lowerValue,ite_eq_right (fun hh => h ((Fraction.lt_iff_cross b a).mpr hh)),min_eq_left (le_of_not_gt h)]

def raiseLower (W : IntegerWindow) (x : Fraction) : IntegerWindow :=
  { W with lower := some (W.lower.elim x (higher x)) }

def lowerUpper (W : IntegerWindow) (x : Fraction) : IntegerWindow :=
  { W with upper := some (W.upper.elim x (lowerValue x)) }

private theorem raiseLower_decode (W : IntegerWindow) (x : Fraction) :
    (W.raiseLower x).decode = W.decode.raiseLower x.value := by
  cases W with
  | mk lo hi ok => cases lo <;> simp [raiseLower,decode,Window.raiseLower,higher_value]

private theorem lowerUpper_decode (W : IntegerWindow) (x : Fraction) :
    (W.lowerUpper x).decode = W.decode.lowerUpper x.value := by
  cases W with
  | mk lo hi ok => cases hi <;> simp [lowerUpper,decode,Window.lowerUpper,lower_value]

/-- Store the crossing as the two integer differences which define it. -/
def intersect (W : IntegerWindow) (a b : Int) : IntegerWindow :=
  if h : 0 < a then W.raiseLower ⟨-b,a,h⟩
  else if h' : a < 0 then W.lowerUpper ⟨b,-a,neg_pos.mpr h'⟩
  else { W with possible := W.possible && decide (0 < b) }

theorem intersect_decode (W : IntegerWindow) (a b : Int) :
    (W.intersect a b).decode = W.decode.intersect (a : ℝ) (b : ℝ) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have hR : (a : ℝ) < 0 := by exact_mod_cast h
    rw [intersect,dite_eq_right h.not_gt,dite_eq_left h,lowerUpper_decode,Window.intersect,ite_eq_right hR.not_gt,ite_eq_left hR]
    simp [Fraction.value,div_neg_eq_neg_div,neg_div]
  · have hB : (0 : ℝ) < b ↔ (0 : Int) < b := by norm_cast
    simp [intersect,decode,Window.intersect,hB]
  · have hR : (0 : ℝ) < a := by exact_mod_cast h
    rw [intersect,dite_eq_left h,raiseLower_decode,Window.intersect,ite_eq_left hR]
    simp [Fraction.value]

def update (d : IntegerData P) (p : Fin n) (upper : Bool) (W : IntegerWindow) (q : Fin n) : IntegerWindow :=
  if q = p then W else
    let (u,v) := if upper then (p,q) else (q,p)
    W.intersect (d.x u-d.x v) (d.y u-d.y v)

theorem update_decode (d : IntegerData P) (p q : Fin n) (upper : Bool) (W : IntegerWindow) :
    (update d p upper W q).decode = Window.update P p upper W.decode q := by
  by_cases h : q = p
  · simp [update,Window.update,h]
  · rw [update,Window.update,ite_eq_right h,ite_eq_right h]
    rw [← d.represents p,← d.represents q]
    cases upper <;> simp [intersect_decode,Int.cast_sub]

def Fits (B : Int) (W : IntegerWindow) : Prop :=
  (∀ x ∈ W.lower, x.Fits B) ∧ (∀ x ∈ W.upper, x.Fits B)

private theorem higher_fits {B : Int} {a b : Fraction} (ha : a.Fits B) (hb : b.Fits B) :
    (higher a b).Fits B := by
  unfold higher
  split <;> assumption

private theorem lower_fits {B : Int} {a b : Fraction} (ha : a.Fits B) (hb : b.Fits B) :
    (lowerValue a b).Fits B := by
  unfold lowerValue
  split <;> assumption

private theorem raiseLower_fits {B : Int} {W : IntegerWindow} {x : Fraction} (hW : W.Fits B) (hx : x.Fits B) :
    (W.raiseLower x).Fits B := by
  refine ⟨fun f hf => ?_,hW.2⟩
  have he := Option.mem_some_iff.mp hf
  subst f
  cases h : W.lower with
  | none => simpa [h] using hx
  | some a => simpa [h] using higher_fits hx (hW.1 a (by simp [h]))

private theorem lowerUpper_fits {B : Int} {W : IntegerWindow} {x : Fraction} (hW : W.Fits B) (hx : x.Fits B) :
    (W.lowerUpper x).Fits B := by
  refine ⟨hW.1,fun f hf => ?_⟩
  have he := Option.mem_some_iff.mp hf
  subst f
  cases h : W.upper with
  | none => simpa [h] using hx
  | some a => simpa [h] using lower_fits hx (hW.2 a (by simp [h]))

theorem intersect_fits {B a b : Int} {W : IntegerWindow} (hW : W.Fits B) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    (W.intersect a b).Fits B := by
  unfold intersect
  split
  · rename_i h
    apply raiseLower_fits hW
    exact ⟨by simpa using hb,(abs_le.mp ha).2⟩
  · split
    · apply lowerUpper_fits hW
      refine ⟨hb,?_⟩
      change -a ≤ B
      exact neg_le.mpr (abs_le.mp ha).1
    · exact hW

theorem update_fits (d : IntegerData P) (p q : Fin n) (upper : Bool) {W : IntegerWindow} {B : Int}
    (hW : W.Fits (2*B)) (hB : ∀ v, |d.x v| ≤ B ∧ |d.y v| ≤ B) : (update d p upper W q).Fits (2*B) := by
  have hDiff (u v : Fin n) : |d.x u-d.x v| ≤ 2*B ∧ |d.y u-d.y v| ≤ 2*B := by
    exact ⟨(abs_sub _ _).trans (by linarith [(hB u).1,(hB v).1]),(abs_sub _ _).trans (by linarith [(hB u).2,(hB v).2])⟩
  by_cases h : q = p
  · simpa [update,h] using hW
  · rw [update,ite_eq_right h]
    cases upper
    · exact intersect_fits hW (hDiff q p).1 (hDiff q p).2
    · exact intersect_fits hW (hDiff p q).1 (hDiff p q).2

end IntegerWindow

def scanIntegerWindow (d : IntegerData P) (p : Fin n) (upper : Bool) (vs : List (Fin n)) : Counted IntegerWindow :=
  ⟨vs.foldl (IntegerWindow.update d p upper) IntegerWindow.full,32*vs.length+2⟩

theorem scanIntegerWindow_decode (d : IntegerData P) (p : Fin n) (upper : Bool) (vs : List (Fin n)) :
    (scanIntegerWindow d p upper vs).out.decode = (scanWindow P p upper vs).out := by
  have h (W : IntegerWindow) (xs : List (Fin n)) :
      (xs.foldl (IntegerWindow.update d p upper) W).decode = xs.foldl (Window.update P p upper) W.decode := by
    induction xs generalizing W with
    | nil => rfl
    | cons q rest ih => rw [List.foldl_cons,List.foldl_cons,ih,IntegerWindow.update_decode]
  exact h IntegerWindow.full vs

theorem scanIntegerWindow_fits (d : IntegerData P) (p : Fin n) (upper : Bool) (vs : List (Fin n)) {B : Int}
    (hB : ∀ v, |d.x v| ≤ B ∧ |d.y v| ≤ B) : (scanIntegerWindow d p upper vs).out.Fits (2*B) := by
  have h (W : IntegerWindow) (xs : List (Fin n)) (hW : W.Fits (2*B)) :
      (xs.foldl (IntegerWindow.update d p upper) W).Fits (2*B) := by
    induction xs generalizing W with
    | nil => exact hW
    | cons q rest ih => exact ih _ (IntegerWindow.update_fits d p q upper hW hB)
  exact h IntegerWindow.full vs (by simp [IntegerWindow.full,IntegerWindow.Fits])

theorem integerWindow_cross_products {B : Int} {current crossing : Fraction}
    (hCurrent : current.Fits (2*B)) (hCrossing : crossing.Fits (2*B)) :
    |current.num*crossing.den| ≤ (2*B)^2 ∧ |crossing.num*current.den| ≤ (2*B)^2 :=
  Fraction.sideProducts_fit hCurrent hCrossing

def selectedIntegerWindows (d : IntegerData P) : Counted (List (Fin n × IntegerWindow × IntegerWindow)) :=
  let optimum := solveIntegerExposed d
  let vs := optimum.out
  ⟨vs.map fun p => (p,(scanIntegerWindow d p true vs).out,(scanIntegerWindow d p false vs).out),
    optimum.steps+vs.length*(64*vs.length+12)+4⟩

theorem selectedIntegerWindows_correct (d : IntegerData P) :
    let vs := (solveIntegerExposed d).out
    ((selectedIntegerWindows d).out.map Prod.fst = vs) ∧
      ∀ p upper lower, (p,upper,lower) ∈ (selectedIntegerWindows d).out →
        (∀ t, upper.decode.contains t ↔ EnvelopeAt P vs.toFinset p true t) ∧
        (∀ t, lower.decode.contains t ↔ EnvelopeAt P vs.toFinset p false t) := by
  intro vs
  constructor
  · simp [selectedIntegerWindows,List.map_map,Function.comp_def,vs]
  · intro p upper lower h
    obtain ⟨v,_,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,hu,hl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    rw [← hu,← hl,scanIntegerWindow_decode,scanIntegerWindow_decode]
    exact ⟨scanWindow_correct P v true vs,scanWindow_correct P v false vs⟩

theorem selectedIntegerWindows_maximum (d : IntegerData P) :
    let vs := (selectedIntegerWindows d).out.map Prod.fst
    AllEnvelope P vs.toFinset ∧ ∀ S, AllEnvelope P S → S.card ≤ vs.length := by
  dsimp only
  rw [(selectedIntegerWindows_correct d).1]
  have h := solveIntegerExposed_optimal d
  exact ⟨envelope_of_exposed (exposed_of_ccw h.order h.nodup),fun S hS => h.best S (position_of_exposed (exposed_of_envelope hS))⟩

theorem selectedIntegerWindows_steps (d : IntegerData P) :
    (selectedIntegerWindows d).steps ≤ (solveIntegerExposed d).steps+n*(64*n+12)+4 := by
  let result := solveIntegerExposed d
  have hN := (solveIntegerExposed_optimal d).nodup
  have hCard := result.out.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup hN,Fintype.card_fin] at hCard
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hCard
    (Nat.add_le_add_right (Nat.mul_le_mul_left 64 hCard) _)) _) _

theorem selectedIntegerWindows_width (d : IntegerData P) {B : Int}
    (hB : ∀ v, |d.x v| ≤ B ∧ |d.y v| ≤ B) (p : Fin n) (upper lower : IntegerWindow)
    (h : (p,upper,lower) ∈ (selectedIntegerWindows d).out) : upper.Fits (2*B) ∧ lower.Fits (2*B) := by
  obtain ⟨v,_,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,hu,hl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  rw [← hu,← hl]
  exact ⟨scanIntegerWindow_fits d v true _ hB,scanIntegerWindow_fits d v false _ hB⟩

end
end ConvexLean.ExposedSubsets
