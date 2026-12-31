import ConvexLean.AreaMeshCavityGroups

/-! Read directed cavity sides from the incident faces and follow their boundary. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)

variable {n : ℕ}

def FaceCorners.oppositeSide (face : FaceCorners n) (v : Fin n) : Option (Fin n × Fin n) :=
  if v = face.a then some (face.b, face.c)
  else if v = face.b then some (face.c, face.a)
  else if v = face.c then some (face.a, face.b)
  else none

theorem FaceCorners.oppositeSide_exists (face : FaceCorners n) (v : Fin n) :
    (∃ side, face.oppositeSide v = some side) ↔ face.contains v := by
  by_cases ha : v = face.a
  · simp only [FaceCorners.oppositeSide, ite_eq_left ha]; simp [FaceCorners.contains, ha]
  by_cases hb : v = face.b
  · simp only [FaceCorners.oppositeSide, ite_eq_right ha, ite_eq_left hb]; simp [FaceCorners.contains, hb]
  by_cases hc : v = face.c
  · simp only [FaceCorners.oppositeSide, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]
    simp [FaceCorners.contains, hc]
  · simp [FaceCorners.oppositeSide, FaceCorners.contains, ha, hb, hc]

theorem FaceCorners.oppositeSide_turn (face : FaceCorners n) (P : Input n) (v : Fin n) (e : Fin n × Fin n)
    (hFace : 0 < orient (P.pt face.a) (P.pt face.b) (P.pt face.c)) (he : face.oppositeSide v = some e) :
    0 < orient (P.pt v) (P.pt e.1) (P.pt e.2) := by
  have hB : 0 < orient (P.pt face.b) (P.pt face.c) (P.pt face.a) := by
    rw [← orient_cycle (P.pt face.a) (P.pt face.b) (P.pt face.c)]
    exact hFace
  have hC : 0 < orient (P.pt face.c) (P.pt face.a) (P.pt face.b) := by
    rw [← orient_cycle (P.pt face.b) (P.pt face.c) (P.pt face.a)]
    exact hB
  by_cases ha : v = face.a
  · obtain rfl : (face.b, face.c) = e := by simpa only [FaceCorners.oppositeSide, ite_eq_left ha, Option.some.injEq] using he
    simpa [ha] using hFace
  by_cases hb : v = face.b
  · obtain rfl : (face.c, face.a) = e := by
      simpa only [FaceCorners.oppositeSide, ite_eq_right ha, ite_eq_left hb, Option.some.injEq] using he
    simpa [hb] using hB
  by_cases hc : v = face.c
  · obtain rfl : (face.a, face.b) = e := by
      simpa only [FaceCorners.oppositeSide, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc, Option.some.injEq] using he
    simpa [hc] using hC
  · simp [FaceCorners.oppositeSide, ha, hb, hc] at he

def readCavitySides (faces : Array (FaceCorners n)) (v : Fin n) (indices : List (Fin faces.size)) :
    Counted (List (Fin n × Fin n)) :=
  ⟨indices.filterMap (fun i => faces[i.val].oppositeSide v), 12 * indices.length + 4⟩

theorem readCavitySides_verified (faces : Array (FaceCorners n)) (v : Fin n) (indices : List (Fin faces.size))
    (hFaces : ∀ i ∈ indices, faces[i.val].contains v) :
    let r := readCavitySides faces v indices
    r.out.length = indices.length ∧ r.steps = 12 * indices.length + 4 ∧
    ∀ side, side ∈ r.out ↔ ∃ i ∈ indices, faces[i.val].oppositeSide v = some side := by
  refine ⟨?_, rfl, fun side => List.mem_filterMap⟩
  change (indices.filterMap (fun i : Fin faces.size => faces[i.val].oppositeSide v)).length = indices.length
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨side, he⟩ := (faces[i.val].oppositeSide_exists v).mpr (hFaces i List.mem_cons_self)
    simp only [List.filterMap_cons, he, List.length_cons]
    rw [ih (fun j hj => hFaces j (List.mem_cons_of_mem _ hj))]

private def findCavityNext (u : Fin n) : List (Fin n × Fin n) → Counted (Option (Fin n))
  | [] => ⟨none, 4⟩
  | e :: es =>
    if e.1 = u then ⟨some e.2, 8⟩
    else
      let tail := findCavityNext u es
      ⟨tail.out, tail.steps + 8⟩

private theorem findCavityNext_steps (u : Fin n) (sides : List (Fin n × Fin n)) :
    (findCavityNext u sides).steps ≤ 8 * sides.length + 4 := by
  induction sides with
  | nil => simp [findCavityNext]
  | cons e es ih =>
    by_cases h : e.1 = u <;> simp only [findCavityNext, h, ite_true, ite_false, List.length_cons] <;> omega

private theorem findCavityNext_out (u next : Fin n) (sides : List (Fin n × Fin n))
    (hIn : (u, next) ∈ sides) (hUnique : ∀ v, (u, v) ∈ sides → v = next) :
    (findCavityNext u sides).out = some next := by
  induction sides with
  | nil => simp at hIn
  | cons e es ih =>
    by_cases h : e.1 = u
    · have he : (u, e.2) = e := Prod.ext h.symm rfl
      have hm : (u, e.2) ∈ e :: es := List.mem_cons.mpr (Or.inl he)
      simp only [findCavityNext, ite_eq_left h, hUnique e.2 hm]
    · have he : (u, next) ≠ e := fun he => h (congrArg Prod.fst he).symm
      simp only [findCavityNext, ite_eq_right h]
      exact ih ((List.mem_cons.mp hIn).resolve_left he) (fun v hv => hUnique v (List.mem_cons_of_mem _ hv))

def walkCavityBoundary (sides : List (Fin n × Fin n)) : ℕ → Fin n → Counted (Option (List (Fin n) × Fin n))
  | 0, u => ⟨some ([], u), 4⟩
  | fuel + 1, u =>
    let next := findCavityNext u sides
    match next.out with
    | none => ⟨none, next.steps + 8⟩
    | some v =>
      let tail := walkCavityBoundary sides fuel v
      ⟨tail.out.map (fun result => (u :: result.1, result.2)), next.steps + tail.steps + 8⟩

theorem walkCavityBoundary_steps (sides : List (Fin n × Fin n)) (fuel : ℕ) (u : Fin n) :
    (walkCavityBoundary sides fuel u).steps ≤ fuel * (8 * sides.length + 12) + 4 := by
  induction fuel generalizing u with
  | zero => simp [walkCavityBoundary]
  | succ fuel ih =>
    have hs := findCavityNext_steps u sides
    cases h : (findCavityNext u sides).out with
    | none => simp only [walkCavityBoundary, h]; rw [Nat.succ_mul]; omega
    | some v =>
      have ht := ih v
      simp only [walkCavityBoundary, h]
      rw [Nat.succ_mul]
      omega

def cavityOrbit (next : Fin n → Fin n) : ℕ → Fin n → List (Fin n) × Fin n
  | 0, u => ([], u)
  | fuel + 1, u =>
    let tail := cavityOrbit next fuel (next u)
    (u :: tail.1, tail.2)

theorem walkCavityBoundary_exact (sides : List (Fin n × Fin n)) (next : Fin n → Fin n) (active : Fin n → Prop)
    (hStep : ∀ u, active u → active (next u)) (hIn : ∀ u, active u → (u, next u) ∈ sides)
    (hUnique : ∀ u v, active u → (u, v) ∈ sides → v = next u) (fuel : ℕ) (start : Fin n) (hs : active start) :
    (walkCavityBoundary sides fuel start).out = some (cavityOrbit next fuel start) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    have hn := findCavityNext_out start (next start) sides (hIn start hs) (fun v => hUnique start v hs)
    simp only [walkCavityBoundary, hn, ih (next start) (hStep start hs), Option.map_some, cavityOrbit]

end ConvexLean.AreaPointLocation
