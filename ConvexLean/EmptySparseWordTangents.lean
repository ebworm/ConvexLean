import ConvexLean.EmptySparseWordHull
import ConvexLean.RayCutPlan

/-! Tangent contact scans and cut planning with integer-backed slope
comparisons. Contact tables store vertex indices. -/

namespace ConvexLean.EmptySparseWords

open Cost (Counted)
open GeometricWordSize RaySearch

variable {n : ℕ} {V : Type*}

def scanWord (d : Coordinates n) (rev : Bool) (p : Fin n) (id : V → Fin n) :
    List V → Counted (RayTangents.Scan V)
  | [] => ⟨⟨[], []⟩, 4⟩
  | z :: rest =>
    let suffix := scanWord d rev p id rest
    let trimmed := trimWord d rev p id z suffix.out.hull
    ⟨⟨z :: trimmed.out, (z, trimmed.out.head?) :: suffix.out.contacts⟩,
      suffix.steps + trimmed.steps + 20⟩

theorem scanWord_steps_amortized (d : Coordinates n) (rev : Bool) (p : Fin n)
    (id : V → Fin n) (xs : List V) :
    (scanWord d rev p id xs).steps + 1179656 * (scanWord d rev p id xs).out.hull.length ≤
      2359324 * xs.length + 4 := by
  induction xs with
  | nil => simp [scanWord]
  | cons z xs ih =>
    have hTrim := trimWord_steps d rev p id z (scanWord d rev p id xs).out.hull
    simp only [scanWord, List.length_cons]
    omega

def planListsWord [LinearOrder V] (d : Coordinates n) (rev : Bool) (p : Fin n)
    (id : V → Fin n) (left right : List V) (inRight : V → Bool) :
    Counted (List (V × CutChoice V)) :=
  let inside := scanWord d rev p id left
  let combined := scanWord d rev p id (left ++ right)
  let l := inside.out.contacts.toArray
  let c := combined.out.contacts.toArray
  let first := right.head?
  ⟨List.ofFn (fun i : Fin left.length =>
      let v := left[i.val]'i.isLt
      (v, (planCut inRight (l.getD i.val (v, none)).2 (c.getD i.val (v, none)).2 first).out)),
    inside.steps + combined.steps + 44 * left.length + 8 * right.length + 12⟩

theorem planListsWord_steps [LinearOrder V] (d : Coordinates n) (rev : Bool) (p : Fin n)
    (id : V → Fin n) (left right : List V) (inRight : V → Bool) :
    (planListsWord d rev p id left right inRight).steps ≤
      4718692 * left.length + 2359332 * right.length + 20 := by
  have hLeft := scanWord_steps_amortized d rev p id left
  have hCombined := scanWord_steps_amortized d rev p id (left ++ right)
  simp only [planListsWord, List.length_append, Nat.mul_add] at hCombined ⊢
  omega

variable [LinearOrder V]
variable {T : Terrain V} {d : Coordinates n} {rev : Bool} {p : Fin n} {id : V → Fin n}

theorem scanWord_refines (h : TerrainRealizes T d rev p id) (xs : List V) :
    (scanWord d rev p id xs).out = (RayTangents.scan T xs).out := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [scanWord, RayTangents.scan, ih, trimWord_out h]

theorem planListsWord_refines (h : TerrainRealizes T d rev p id) (left right : List V)
    (inRight : V → Bool) :
    (planListsWord d rev p id left right inRight).out = (planLists T left right inRight).out := by
  simp only [planListsWord, planLists, scanWord_refines h]

theorem planListsWord_verified (h : TerrainRealizes T d rev p id) (cut : OrderedGraph.Cut V)
    (left right : List V) (hL : left.toFinset = cut.left) (hR : right.toFinset = cut.right)
    (hOrd : (left ++ right).Pairwise (· < ·)) (hCut : ∀ v ∈ cut.left, Cut v cut.left cut.right)
    (inRight : V → Bool) (hIn : ∀ v, inRight v ↔ v ∈ cut.right) :
    let run := planListsWord d rev p id left right inRight
    run.out.map Prod.fst = left ∧
      (∀ v choice, (v, choice) ∈ run.out → choice.Valid T cut v) ∧
      run.steps ≤ 4718692 * left.length + 2359332 * right.length + 20 := by
  obtain ⟨hRows, hValid⟩ := planLists_verified T cut left right hL hR hOrd hCut inRight hIn
  rw [← planListsWord_refines h left right inRight] at hRows hValid
  exact ⟨hRows, hValid, planListsWord_steps d rev p id left right inRight⟩

end ConvexLean.EmptySparseWords
