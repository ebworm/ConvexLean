import ConvexLean.PolygonTriangulationLoop

/-! The recursive program splits a boundary into two smaller loops and
collects the triangles in clockwise order. -/
namespace ConvexLean.PolygonVisibility

open Cost (Counted)
open Projection (triangle)

noncomputable section

variable {n : ℕ}

abbrev BoundaryTriangle (n : ℕ) := Vector (Fin n) 3

def BoundaryTriangle.region (P : Input n) (t : BoundaryTriangle n) : Set Point :=
  triangle (P.pt (t.get 0)) (P.pt (t.get 1)) (P.pt (t.get 2))

def BoundaryTriangle.clockwise (P : Input n) (t : BoundaryTriangle n) : Prop :=
  orient (P.pt (t.get 0)) (P.pt (t.get 1)) (P.pt (t.get 2)) < 0

def PolygonLoop.baseTriangle (L : PolygonLoop n) (h : L.size = 3) : BoundaryTriangle n :=
  let ids := L.index
  Vector.ofFn fun i => ids.get (Fin.cast h.symm (if i = 0 then 0 else if i = 1 then 2 else 1))

def triangleUnion (P : Input n) (triangles : List (BoundaryTriangle n)) : Set Point :=
  {x | ∃ t ∈ triangles, x ∈ t.region P}

structure BoundaryMesh (P : Input n) (R : Set Point) (triangles : List (BoundaryTriangle n)) : Prop where
  cover : triangleUnion P triangles = R
  clockwise : ∀ t ∈ triangles, t.clockwise P
  disjoint : triangles.Pairwise (fun a b => Disjoint (interior (a.region P)) (interior (b.region P)))

theorem BoundaryMesh.append {P : Input n} {A B : Set Point} {a b : List (BoundaryTriangle n)}
    (hA : BoundaryMesh P A a) (hB : BoundaryMesh P B b) (hDisjoint : Disjoint (interior A) (interior B)) :
    BoundaryMesh P (A ∪ B) (a ++ b) := by
  constructor
  · rw [← hA.cover, ← hB.cover]
    ext x
    simp only [triangleUnion, Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ht.elim (fun h => Or.inl ⟨t, h, hx⟩) (fun h => Or.inr ⟨t, h, hx⟩)
    · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
      · exact ⟨t, Or.inl ht, hx⟩
      · exact ⟨t, Or.inr ht, hx⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hA.clockwise t) (hB.clockwise t)
  · refine List.pairwise_append.mpr ⟨hA.disjoint, hB.disjoint, ?_⟩
    intro t ht u hu
    have hT : t.region P ⊆ A := fun x hx => hA.cover ▸ (show x ∈ triangleUnion P a from ⟨t, ht, hx⟩)
    have hU : u.region P ⊆ B := fun x hx => hB.cover ▸ (show x ∈ triangleUnion P b from ⟨u, hu, hx⟩)
    exact hDisjoint.mono (interior_mono hT) (interior_mono hU)

def triangulateLoop (P : Input n) : ℕ → PolygonLoop n → Counted (Option (List (BoundaryTriangle n)))
  | 0, _ => ⟨none, 4⟩
  | fuel + 1, L =>
    if hBase : L.size = 3 then ⟨some [L.baseTriangle hBase], 20⟩ else
      if hLarge : 3 < L.size then
        let split := L.split P hLarge
        match split.out with
        | none => ⟨none, split.steps + 12⟩
        | some cut =>
          let a := triangulateLoop P fuel cut.left
          match a.out with
          | none => ⟨none, split.steps + a.steps + 16⟩
          | some l =>
            let b := triangulateLoop P fuel cut.right
            match b.out with
            | none => ⟨none, split.steps + a.steps + b.steps + 20⟩
            | some r => ⟨some (l ++ r), split.steps + a.steps + b.steps + 12 * l.length + 24⟩
      else ⟨none, 12⟩

inductive LoopRegionCertificate (P : Input n) : PolygonLoop n → Set Point → Prop
  | triangle {L : PolygonLoop n} (h : L.size = 3) (hClockwise : (L.baseTriangle h).clockwise P) :
      LoopRegionCertificate P L ((L.baseTriangle h).region P)
  | split {L : PolygonLoop n} {R A B : Set Point} (hn : 3 < L.size) (cut : L.Cut)
      (hCut : (L.split P hn).out = some cut) (hCover : A ∪ B = R) (hDisjoint : Disjoint (interior A) (interior B))
      (hLeft : LoopRegionCertificate P cut.left A) (hRight : LoopRegionCertificate P cut.right B) : LoopRegionCertificate P L R

private theorem split_quadratic_credit {L : PolygonLoop n} (cut : L.Cut) :
    (cut.left.size - 2) ^ 2 + (cut.right.size - 2) ^ 2 + (L.size - 2) ≤ (L.size - 2) ^ 2 := by
  let a := cut.left.size - 2
  let b := cut.right.size - 2
  have hA := cut.leftMin
  have hB := cut.rightMin
  have hTotal := cut.total
  have hSize : L.size - 2 = a + b := by dsimp only [a, b]; omega
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hA' : a ≤ a * b := Nat.le_mul_of_pos_right a hb
  have hB' : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  change a ^ 2 + b ^ 2 + (L.size - 2) ≤ _
  rw [hSize]
  calc
    _ ≤ a ^ 2 + b ^ 2 + (a * b + a * b) := Nat.add_le_add_left (Nat.add_le_add hA' hB') _
    _ = _ := by ring

theorem triangulateLoop_verified {P : Input n} {R : Set Point} {L : PolygonLoop n} (hGeometry : LoopRegionCertificate P L R)
    (fuel : ℕ) (hFuel : L.size ≤ fuel) :
    ∃ faces, (triangulateLoop P fuel L).out = some faces ∧ BoundaryMesh P R faces ∧
      faces.length = L.size - 2 ∧ (triangulateLoop P fuel L).steps ≤ 1000 * (L.size - 2) ^ 2 := by
  induction hGeometry generalizing fuel with
  | @triangle L hSize hClockwise =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      refine ⟨[L.baseTriangle hSize], ?_, ⟨?_, ?_, by simp⟩, ?_, ?_⟩
      · simp only [triangulateLoop, dite_eq_left hSize]
      · ext x
        simp [triangleUnion]
      · intro t ht
        exact (List.mem_singleton.mp ht).symm ▸ hClockwise
      · simp [hSize]
      · simp [triangulateLoop, hSize]
  | @split L R A B hn cut hCut hCover hDisjoint _ _ ihL ihR =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hl := cut.leftSmaller
      have hr := cut.rightSmaller
      obtain ⟨l, hL, hMeshL, hCountL, hTimeL⟩ := ihL fuel (by omega)
      obtain ⟨r, hR, hMeshR, hCountR, hTimeR⟩ := ihR fuel (by omega)
      have hBase : L.size ≠ 3 := by omega
      have hNode := L.split_steps P hn
      have hTotal := cut.total
      have hLeft := cut.leftMin
      have hRight := cut.rightMin
      have hCredit := Nat.mul_le_mul_left 1000 (split_quadratic_credit cut)
      simp only [Nat.mul_add] at hCredit
      refine ⟨l ++ r, ?_, hCover ▸ hMeshL.append hMeshR hDisjoint, ?_, ?_⟩
      · simp only [triangulateLoop, dite_eq_right hBase, dite_eq_left hn, hCut, hL, hR]
      · simp only [List.length_append, hCountL, hCountR]
        omega
      · simp only [triangulateLoop, dite_eq_right hBase, dite_eq_left hn, hCut, hL, hR]
        omega

end
end ConvexLean.PolygonVisibility
