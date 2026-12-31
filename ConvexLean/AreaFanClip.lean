import ConvexLean.AreaFanTriangle

/-! Counted ear clipping for a radial cavity, with exact region preservation. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open Projection (triangle)
open scoped Classical

noncomputable section

private def radialStrip (p : Point) : Point → List Point → Point → Set Point
  | a, [], last => triangle p a last
  | a, b :: bs, last => triangle p a b ∪ radialStrip p b bs last

def radialRegion (p : Point) : List Point → Set Point
  | [] => ∅
  | a :: bs => radialStrip p a bs a

private theorem radialStrip_append_one (p a b last : Point) (xs : List Point) :
    radialStrip p a (xs ++ [b]) last = radialStrip p a xs b ∪ triangle p b last := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, radialStrip, ih, Set.union_assoc]

private def rotateCorner : List Point → List Point
  | [] => []
  | a :: bs => bs ++ [a]

private theorem rotateCorner_length (vs : List Point) : (rotateCorner vs).length = vs.length := by
  cases vs <;> simp [rotateCorner]

private theorem rotateCorner_region (p : Point) (vs : List Point) : radialRegion p (rotateCorner vs) = radialRegion p vs := by
  cases vs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      simp only [rotateCorner, List.cons_append, radialRegion, radialStrip_append_one, radialStrip]
      exact Set.union_comm _ _

structure ClippedEar where
  ear : Triangle
  remaining : List Point

def clipAtHead (p : Point) : List Point → Option ClippedEar
  | a :: b :: c :: d :: rest =>
    if h : (0 < orient p a b ∧ 0 < orient p b c) ∧ FanEar p a b c then
      some ⟨⟨a, b, c, h.2.2⟩, a :: c :: d :: rest⟩
    else none
  | _ => none

theorem clipAtHead_verified {p : Point} {vs : List Point} {clip : ClippedEar}
    (hClip : clipAtHead p vs = some clip) : clip.remaining.length + 1 = vs.length ∧
      radialRegion p vs = clip.ear.closed ∪ radialRegion p clip.remaining := by
  match vs with
  | a :: b :: c :: d :: rest =>
    by_cases h : (0 < orient p a b ∧ 0 < orient p b c) ∧ FanEar p a b c
    · simp only [clipAtHead, dite_eq_left h, Option.some.injEq] at hClip
      subst clip
      refine ⟨by simp only [List.length_cons], ?_⟩
      simp only [radialRegion, radialStrip, Triangle.closed]
      rw [← Set.union_assoc, replace_radial_ear h.1.1 h.1.2 h.2.1 h.2.2]
      rw [← Projection.triangle_rotate p a c, Set.union_assoc]
    · simp [clipAtHead, h] at hClip
  | [] | [_] | [_, _] | [_, _, _] => simp [clipAtHead] at hClip

def scanClip (p : Point) : ℕ → List Point → Counted (Option ClippedEar)
  | 0, _ => ⟨none, 2⟩
  | fuel + 1, vs =>
    match clipAtHead p vs with
    | some clip => ⟨some clip, 40⟩
    | none =>
      let result := scanClip p fuel (rotateCorner vs)
      ⟨result.out, result.steps + 2 * vs.length + 40⟩

theorem scanClip_verified (p : Point) (fuel : ℕ) (vs : List Point) :
    ((scanClip p fuel vs).steps ≤ fuel * (2 * vs.length + 40) + 2) ∧
    (∀ clip, (scanClip p fuel vs).out = some clip → clip.remaining.length + 1 = vs.length ∧
      radialRegion p vs = clip.ear.closed ∪ radialRegion p clip.remaining) := by
  induction fuel generalizing vs with
  | zero => simp [scanClip]
  | succ fuel ih =>
    cases h : clipAtHead p vs with
    | some clip =>
      simp only [scanClip, h, Option.some.injEq]
      refine ⟨?_, fun t ht => ht ▸ clipAtHead_verified h⟩
      rw [Nat.succ_mul fuel]
      omega
    | none =>
      obtain ⟨hSteps, hOut⟩ := ih (rotateCorner vs)
      rw [rotateCorner_length] at hSteps
      simp only [scanClip, h]
      refine ⟨?_, ?_⟩
      · rw [Nat.succ_mul fuel]
        omega
      · intro t ht
        simpa only [rotateCorner_length, rotateCorner_region] using hOut t ht

/-- Scanning at most once around the boundary finds any available ear. -/
theorem scanClip_complete (p : Point) {fuel k : ℕ} (vs : List Point) (hk : k < fuel)
    (hEar : ∃ t, clipAtHead p ((rotateCorner^[k]) vs) = some t) :
    ∃ clip, (scanClip p fuel vs).out = some clip := by
  induction k generalizing fuel vs with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨t, ht⟩ := hEar
      change clipAtHead p vs = some t at ht
      exact ⟨t, by simp only [scanClip, ht]⟩
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases ht : clipAtHead p vs with
      | some t => exact ⟨t, by simp only [scanClip, ht]⟩
      | none =>
        rw [Function.iterate_succ_apply] at hEar
        obtain ⟨t, he⟩ := ih (rotateCorner vs) (Nat.lt_of_succ_lt_succ hk) hEar
        exact ⟨t, by simp only [scanClip, ht, he]⟩

def triangleRegion (ts : List Triangle) : Set Point :=
  ts.foldr (fun t region => t.closed ∪ region) ∅

def closeRadialTriangle (p : Point) : List Point → Option Triangle
  | [a, b, c] =>
    if h : 0 < orient a b c ∧ (0 < orient p a b ∧ 0 < orient p b c ∧ 0 < orient p c a) then
      some ⟨a, b, c, h.1⟩
    else none
  | _ => none

theorem closeRadialTriangle_region {p : Point} {vs : List Point} {t : Triangle}
    (he : closeRadialTriangle p vs = some t) : radialRegion p vs = t.closed := by
  match vs with
  | [a, b, c] =>
    by_cases h : 0 < orient a b c ∧ (0 < orient p a b ∧ 0 < orient p b c ∧ 0 < orient p c a)
    · simp only [closeRadialTriangle, dite_eq_left h, Option.some.injEq] at he
      subst t
      simp only [radialRegion, radialStrip, Triangle.closed, ← Set.union_assoc]
      exact triangle_radial_coverage h.2.1 h.2.2.1 h.2.2.2
    · simp [closeRadialTriangle, h] at he
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [closeRadialTriangle] at he

theorem closeRadialTriangle_length {p : Point} {vs : List Point} {t : Triangle}
    (he : closeRadialTriangle p vs = some t) : vs.length = 3 := by
  match vs with
  | [_, _, _] => rfl
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [closeRadialTriangle] at he

def triangulateCavity (p : Point) : ℕ → List Point → Counted (Option (List Triangle))
  | 0, vs => ⟨(closeRadialTriangle p vs).map (fun t => [t]), 32⟩
  | fuel + 1, vs =>
    match closeRadialTriangle p vs with
    | some t => ⟨some [t], 32⟩
    | none =>
      let clip := scanClip p vs.length vs
      match clip.out with
      | none => ⟨none, clip.steps + 36⟩
      | some c =>
        let smaller := triangulateCavity p fuel c.remaining
        ⟨smaller.out.map (List.cons c.ear), clip.steps + smaller.steps + 40⟩

theorem triangulateCavity_verified (p : Point) (fuel : ℕ) (vs : List Point) :
    (triangulateCavity p fuel vs).steps ≤ fuel * (vs.length * (2 * vs.length + 40) + 42) + 36 ∧
    (∀ ts, (triangulateCavity p fuel vs).out = some ts → radialRegion p vs = triangleRegion ts) := by
  induction fuel generalizing vs with
  | zero =>
    simp only [triangulateCavity, Nat.zero_mul, Nat.zero_add]
    refine ⟨by decide, ?_⟩
    intro ts h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa only [triangleRegion, List.foldr_cons, List.foldr_nil, Set.union_empty] using closeRadialTriangle_region ht
  | succ fuel ih =>
    cases h : closeRadialTriangle p vs with
    | some t =>
      simp only [triangulateCavity, h, Option.some.injEq]
      refine ⟨by omega, ?_⟩
      rintro ts rfl
      simpa only [triangleRegion, List.foldr_cons, List.foldr_nil, Set.union_empty] using closeRadialTriangle_region h
    | none =>
      let clip := scanClip p vs.length vs
      obtain ⟨hcSteps, hcOut⟩ := scanClip_verified p vs.length vs
      change clip.steps ≤ vs.length * (2 * vs.length + 40) + 2 at hcSteps
      cases he : clip.out with
      | none =>
        have hClip : (scanClip p vs.length vs).out = none := he
        simp only [triangulateCavity, h, hClip]
        refine ⟨?_, by intro ts ht; cases ht⟩
        rw [Nat.succ_mul fuel]
        change clip.steps + 36 ≤ _
        omega
      | some c =>
        have hClip : (scanClip p vs.length vs).out = some c := he
        obtain ⟨hSize, hRegion⟩ := hcOut c hClip
        obtain ⟨hSmall, hOut⟩ := ih c.remaining
        have hLen : c.remaining.length ≤ vs.length := by omega
        have hCost : (triangulateCavity p fuel c.remaining).steps ≤
            fuel * (vs.length * (2 * vs.length + 40) + 42) + 36 :=
          hSmall.trans (Nat.add_le_add_right (Nat.mul_le_mul_left fuel
          (Nat.add_le_add_right (Nat.mul_le_mul hLen (by omega)) 42)) 36)
        simp only [triangulateCavity, h, hClip]
        refine ⟨?_, ?_⟩
        · change clip.steps + (triangulateCavity p fuel c.remaining).steps + 40 ≤ _
          rw [Nat.succ_mul fuel]
          omega
        · intro ts ht
          obtain ⟨tail, hTail, rfl⟩ := Option.map_eq_some_iff.mp ht
          rw [hRegion, hOut tail hTail]
          rfl

theorem triangulateCavity_output_size {p : Point} {fuel : ℕ} {vs : List Point} {ts : List Triangle}
    (hOut : (triangulateCavity p fuel vs).out = some ts) : ts.length + 2 = vs.length := by
  induction fuel generalizing vs ts with
  | zero =>
    simp only [triangulateCavity] at hOut
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hOut
    rw [closeRadialTriangle_length ht]
    rfl
  | succ fuel ih =>
    cases h : closeRadialTriangle p vs with
    | some t =>
      simp only [triangulateCavity, h, Option.some.injEq] at hOut
      subst ts
      rw [closeRadialTriangle_length h]
      rfl
    | none =>
      cases hClip : (scanClip p vs.length vs).out with
      | none => simp [triangulateCavity, h, hClip] at hOut
      | some clip =>
        simp only [triangulateCavity, h, hClip] at hOut
        obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp hOut
        have hLen := ih ht
        have hRemaining := ((scanClip_verified p vs.length vs).2 _ hClip).1
        simp only [List.length_cons]
        omega

end
end ConvexLean.AreaPointLocation
