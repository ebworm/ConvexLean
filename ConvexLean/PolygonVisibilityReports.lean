import ConvexLean.PolygonSideCount
import ConvexLean.PolygonFanPrepare

/-! An exact counted visibility report from explicit polygon sides.
    The faster triangulation-based reporter is a separate interface. -/
noncomputable section

namespace ConvexLean.PolygonVisibility.VisibilityReports

open Cost (Counted)
open VisibilityTest

variable {n : ℕ} {P : Input n} {R : Set Point}

abbrev Edge (n : ℕ) := Fin n × Fin n

def crossesBool (a b c d : Point) : Bool :=
  decide (orient a b c * orient a b d < 0) && decide (orient c d a * orient c d b < 0)

theorem crossesBool_spec (a b c d : Point) :
    crossesBool a b c d = true ↔ Crosses a b c d := by
  simp [crossesBool,Crosses]

def wedgeBool {p : Fin n} (L : LocalAngle P R p) (q : Point) : Bool :=
  let incoming := decide (0 ≤ orient (P.pt L.previous) (P.pt p) q)
  let outgoing := decide (0 ≤ orient (P.pt p) (P.pt L.next) q)
  if 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next) then incoming && outgoing else incoming || outgoing

theorem wedgeBool_spec {p : Fin n} (L : LocalAngle P R p) (q : Point) :
    wedgeBool L q = true ↔ InWedge L q := by
  by_cases h : 0 < orient (P.pt L.previous) (P.pt p) (P.pt L.next) <;>
    simp [wedgeBool,InWedge,h]

def clear (P : Input n) (a b : Fin n) : List (Edge n) → Counted Bool
  | [] => ⟨true,4⟩
  | e :: es =>
    if crossesBool (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2) then ⟨false,64⟩
    else
      let tail := clear P a b es
      ⟨tail.out,tail.steps+64⟩

theorem clear_out (P : Input n) (a b : Fin n) (es : List (Edge n)) :
    (clear P a b es).out = true ↔ ∀ e ∈ es, ¬ Crosses (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2) := by
  induction es with
  | nil => simp [clear]
  | cons e es ih =>
    by_cases h : Crosses (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2)
    · have hBool := (crossesBool_spec _ _ _ _).mpr h
      simp [clear,h,hBool]
    · have hBool : crossesBool (P.pt a) (P.pt b) (P.pt e.1) (P.pt e.2) = false :=
        Bool.eq_false_of_not_eq_true (fun ht => h ((crossesBool_spec _ _ _ _).mp ht))
      simp [clear,h,hBool,ih]

theorem clear_steps (P : Input n) (a b : Fin n) (es : List (Edge n)) :
    (clear P a b es).steps ≤ 64*es.length+4 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold clear
    split <;> simp only [List.length_cons,Nat.mul_succ] <;> omega

def test (F : FanModel P R) (sides : List (Edge n)) (a b : Fin n) : Counted Bool :=
  if decide ((P.pt a).1 < (P.pt b).1) && wedgeBool (F.angle a) (P.pt b) then
    let h := clear P a b sides
    ⟨h.out,h.steps+36⟩
  else ⟨false,36⟩

theorem test_out (S : PolygonSides P R) (F : FanModel P R) (a b : Fin n) :
    (test F S.sides.toList a b).out = true ↔ (P.pt a).1 < (P.pt b).1 ∧ Sees R (P.pt a) (P.pt b) := by
  by_cases h : (P.pt a).1 < (P.pt b).1
  · rw [sees_iff S F h]
    cases hw : wedgeBool (F.angle a) (P.pt b)
    · have hNot : ¬ InWedge (F.angle a) (P.pt b) := fun hey => by
        rw [← wedgeBool_spec,hw] at hey
        cases hey
      simp [test,h,hw,hNot]
    · have hYes := (wedgeBool_spec _ _).mp hw
      simp [test,h,hw,hYes,clear_out,Finset.mem_toList]
  · simp [test,h]

theorem test_steps (F : FanModel P R) (sides : List (Edge n)) (a b : Fin n) :
    (test F sides a b).steps ≤ 64*sides.length+40 := by
  have h := clear_steps P a b sides
  unfold test
  split <;> dsimp only <;> omega

def row (F : FanModel P R) (sides : List (Edge n)) (a : Fin n) :
    List (Fin n) → Counted (List (Edge n))
  | [] => ⟨[],4⟩
  | b :: bs =>
    let checked := test F sides a b
    let tail := row F sides a bs
    ⟨if checked.out then (a,b) :: tail.out else tail.out,checked.steps+tail.steps+12⟩

theorem row_out (F : FanModel P R) (sides : List (Edge n)) (a : Fin n) (vs : List (Fin n)) :
    (row F sides a vs).out = (vs.filter fun b => (test F sides a b).out).map (a, ·) := by
  induction vs with
  | nil => rfl
  | cons b bs ih =>
    cases hb : (test F sides a b).out <;> simp [row,ih,hb]

theorem row_steps (F : FanModel P R) (sides : List (Edge n)) (a : Fin n) (vs : List (Fin n)) :
    (row F sides a vs).steps ≤ (64*sides.length+52)*vs.length+4 := by
  induction vs with
  | nil => rfl
  | cons b bs ih =>
    have hb := test_steps F sides a b
    simp only [row,List.length_cons,Nat.mul_succ]
    omega

def rows (F : FanModel P R) (sides : List (Edge n)) (vs : List (Fin n)) :
    List (Fin n) → Counted (List (Edge n))
  | [] => ⟨[],4⟩
  | a :: as =>
    let here := row F sides a vs
    let rest := rows F sides vs as
    ⟨here.out ++ rest.out,here.steps+rest.steps+12*here.out.length+16⟩

theorem rows_out (F : FanModel P R) (sides : List (Edge n)) (vs us : List (Fin n)) :
    (rows F sides vs us).out = us.flatMap (fun a => (vs.filter fun b => (test F sides a b).out).map (a, ·)) := by
  induction us with
  | nil => rfl
  | cons a as ih => simp [rows,row_out,ih]

theorem rows_steps (F : FanModel P R) (sides : List (Edge n)) (vs us : List (Fin n)) :
    (rows F sides vs us).steps ≤ ((64*sides.length+64)*vs.length+20)*us.length+4 := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    have hRow := row_steps F sides a vs
    have hLen : (row F sides a vs).out.length ≤ vs.length := by
      rw [row_out,List.length_map]
      exact List.length_filter_le _ _
    simp only [rows,List.length_cons,Nat.mul_succ,Nat.add_mul] at *
    omega

def scan (S : PolygonSides P R) (F : FanModel P R) : Counted (List (Edge n)) :=
  let sides := S.sides.toList
  let vs := List.finRange n
  let scan := rows F sides vs vs
  ⟨scan.out,scan.steps+8*sides.length+8*n+16⟩

theorem scan_mem (S : PolygonSides P R) (F : FanModel P R) (a b : Fin n) :
    (a,b) ∈ (scan S F).out ↔ (P.pt a).1 < (P.pt b).1 ∧ Sees R (P.pt a) (P.pt b) := by
  simp only [scan,rows_out,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_finRange,true_and,Prod.mk.injEq,test_out]
  constructor
  · rintro ⟨u,v,hVis,rfl,rfl⟩
    exact hVis
  · intro hVis
    exact ⟨a,b,hVis,rfl,rfl⟩

theorem scan_nodup (S : PolygonSides P R) (F : FanModel P R) : (scan S F).out.Nodup := by
  simp only [scan,rows_out,List.nodup_flatMap]
  refine ⟨fun a _ => ((List.nodup_finRange n).filter _).map ?_, (List.nodup_finRange n).imp ?_⟩
  · intro _ _ he
    exact congrArg Prod.snd he
  · intro a b h e he hf
    obtain ⟨_,_,hEq⟩ := List.mem_map.mp he
    obtain ⟨_,_,hEq'⟩ := List.mem_map.mp hf
    exact h ((congrArg Prod.fst hEq).trans (congrArg Prod.fst hEq').symm)

def run (S : PolygonSides P R) (F : FanModel P R) : Counted (FanPrepare.Reports P R) :=
  let checked := scan S F
  ⟨⟨checked.out,scan_nodup S F,
    fun e he => ((scan_mem S F e.1 e.2).mp he).1,
    fun e he => ((scan_mem S F e.1 e.2).mp he).2⟩,checked.steps⟩

theorem run_complete (S : PolygonSides P R) (F : FanModel P R) : (run S F).out.Complete :=
  fun {a b} hX hV => (scan_mem S F a b).mpr ⟨hX,hV⟩

theorem run_steps (S : PolygonSides P R) (F : FanModel P R) :
    (run S F).steps ≤ 128*((n+1)^2*(S.sides.card+1)) := by
  let m := S.sides.card
  let r := rows F S.sides.toList (List.finRange n) (List.finRange n)
  have h := rows_steps F S.sides.toList (List.finRange n) (List.finRange n)
  simp only [List.length_finRange,Finset.length_toList] at h
  change r.steps ≤ ((64*m+64)*n+20)*n+4 at h
  let cap := (n+1)^2*(m+1)
  have hN : n+1 ≤ cap := by
    have hs : n+1 ≤ (n+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    exact hs.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
  have hM : m+1 ≤ cap := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))
  have hBound : 64*(m+1)*(n*n) ≤ 64*cap := by
    have ht : n*n ≤ (n+1)^2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
    calc
        _ ≤ 64*(m+1)*(n+1)^2 := Nat.mul_le_mul_left _ ht
        _ = _ := by dsimp [cap]; ring
  rw [show ((64*m+64)*n+20)*n+4 = 64*(m+1)*(n*n)+20*n+4 by ring] at h
  show r.steps+8*S.sides.toList.length+8*n+16 ≤ 128*((n+1)^2*(m+1))
  rw [Finset.length_toList]
  change r.steps+8*m+8*n+16 ≤ 128*cap
  omega

theorem run_steps_cubic_of_sides (S : PolygonSides P R) (F : FanModel P R)
    (hSides : S.sides.card ≤ 3*n) : (run S F).steps ≤ 384*(n+1)^3 := by
  have hs : S.sides.card+1 ≤ 3*(n+1) := by omega
  calc
    _ ≤ _ := run_steps S F
    _ ≤ 128*((n+1)^2*(3*(n+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ring

theorem run_verified (S : PolygonSides P R) (F : FanModel P R) :
    (run S F).out.Complete ∧ (run S F).steps ≤ 384*(n+1)^3 :=
  ⟨run_complete S F,run_steps_cubic_of_sides S F (S.card_le_three_mul F.horizontal F.generalPosition)⟩

end ConvexLean.PolygonVisibility.VisibilityReports
end
