import ConvexLean.EmptySparseWords

/-! The upper-hull stack stores vertex indices. Each branch compares two
secants by evaluating formulas over integer registers. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch

variable {n : ℕ} {V : Type*}

def trimWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n) (z : V) :
    List V → Counted (List V)
  | a :: b :: rest =>
    let cmp := compareRun d (.secant rev p (id z, id a)) (.secant rev p (id z, id b))
    if cmp.out then
      let next := trimWord d rev p id z (b :: rest)
      ⟨next.out, next.steps + cmp.steps + 16⟩
    else ⟨a :: b :: rest, cmp.steps + 8⟩
  | xs => ⟨xs, 8⟩

def buildWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n) :
    List V → Counted (List V)
  | [] => ⟨[], 4⟩
  | z :: rest =>
    let suffix := buildWord d rev p id rest
    let trimmed := trimWord d rev p id z suffix.out
    ⟨z :: trimmed.out, suffix.steps + trimmed.steps + 12⟩

def bridgeWord [LinearOrder V] (d : Coordinates n) (rev : Bool) (p : Fin n)
    (id : V → Fin n) (isLeft : V → Bool) (xs : List V) : Counted (Option (V × V)) :=
  let hull := buildWord d rev p id xs
  let edge := RayHull.crossing isLeft hull.out
  ⟨edge.out, hull.steps + edge.steps + 12⟩

theorem trimWord_steps (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (z : V) (xs : List V) :
    (trimWord d rev p id z xs).steps + 1179656 * (trimWord d rev p id z xs).out.length ≤
      1179656 * xs.length + 1179648 := by
  induction xs with
  | nil => simp [trimWord]
  | cons a xs ih =>
    cases xs with
    | nil => simp [trimWord]
    | cons b rest =>
      have hc := compareRun_steps d (.secant rev p (id z, id a)) (.secant rev p (id z, id b))
      cases h : (compareRun d (.secant rev p (id z, id a))
          (.secant rev p (id z, id b))).out <;>
        simp only [trimWord, h, Bool.false_eq_true, ite_false, ite_true, List.length_cons] at ih ⊢ <;>
        omega

theorem buildWord_steps (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n)
    (xs : List V) :
    (buildWord d rev p id xs).steps + 1179656 * (buildWord d rev p id xs).out.length ≤
      2359316 * xs.length + 4 := by
  induction xs with
  | nil => simp [buildWord]
  | cons z rest ih =>
    have hTrim := trimWord_steps d rev p id z (buildWord d rev p id rest).out
    simp only [buildWord, List.length_cons]
    omega

section Realization

variable [LinearOrder V]
variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem trimWord_out (h : TerrainRealizes T d rev p id) (z : V) (xs : List V) :
    (trimWord d rev p id z xs).out = (RayHull.trim T z xs).out := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      have hc := compare_slopes h z a z b
      by_cases hz : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · simp only [trimWord, hc.mpr hz, ite_true, RayHull.trim, ite_eq_left hz, ih]
      · have hf : (compareRun d (.secant rev p (id z, id a))
            (.secant rev p (id z, id b))).out = false := Bool.eq_false_iff.mpr fun ht => hz (hc.mp ht)
        simp only [trimWord, hf, Bool.false_eq_true, ite_false, RayHull.trim, ite_eq_right hz]

theorem buildWord_out (h : TerrainRealizes T d rev p id) (xs : List V) :
    (buildWord d rev p id xs).out = (RayHull.build T xs).out := by
  induction xs with
  | nil => rfl
  | cons z rest ih => simp only [buildWord, RayHull.build, trimWord_out h, ih]

theorem bridgeWord_refines (h : TerrainRealizes T d rev p id)
    (isLeft : V → Bool) (xs : List V) :
    (bridgeWord d rev p id isLeft xs).out.map (fun uv =>
      (Operand.secant rev p (id uv.1,id uv.2)).formula.value d) =
      (RayHull.computeBridgeBy T isLeft xs).out := by
  simp only [bridgeWord, RayHull.computeBridgeBy, buildWord_out h, secant_value h]

theorem bridgeWord_steps (hCoords : TerrainRealizes T d rev p id)
    (isLeft : V → Bool) (xs : List V) :
    (bridgeWord d rev p id isLeft xs).steps ≤ 2359324 * xs.length + 24 := by
  have hBuild := buildWord_steps d rev p id xs
  have hCross := RayHull.crossing_steps isLeft (buildWord d rev p id xs).out
  have hLen := (RayHull.build_sublist T xs).length_le
  rw [← buildWord_out hCoords xs] at hLen
  simp only [bridgeWord]
  omega

end Realization

end ConvexLean.EmptySparseWords
