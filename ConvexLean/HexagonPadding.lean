import ConvexLean.HexagonAnyOrder
import ConvexLean.InputPadding
import ConvexLean.RestrictAlphabet

/-! Transfer hexagon representations to inputs of prescribed size. -/

namespace ConvexLean.InputPadding

open PathRepresentation (LabeledDAG)
open HexagonCoordinates (CanonicalHexagon RepresentsHexagonSets)

variable {n m : ℕ} {P : Input n}

theorem Extended.pts_map (R : Extended P m) (s : Finset (Fin n)) :
    pts R.input (s.map R.embed) = pts P s := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨a, ha, (R.points a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨R.embed a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, R.points a⟩

theorem Extended.map_toFinset (R : Extended P m) (vs : List (Fin n)) :
    (vs.map R.embed).toFinset = vs.toFinset.map R.embed := by
  ext v
  rw [List.mem_toFinset, List.mem_map, Finset.mem_map]
  simp only [List.mem_toFinset]

theorem Extended.ccw_map (R : Extended P m) (vs : List (Fin n)) :
    CCW R.input (vs.map R.embed) ↔ CCW P vs := by
  constructor
  · intro h a b c habc
    simpa only [R.points] using h (R.embed a) (R.embed b) (R.embed c) (habc.map R.embed)
  · intro h a b c hTri
    obtain ⟨xs, hxs, hxe⟩ := List.sublist_map_iff.mp hTri
    obtain ⟨u, ys, rfl, rfl, hy⟩ := List.map_eq_cons_iff.mp hxe.symm
    obtain ⟨v, zs, rfl, rfl, hz⟩ := List.map_eq_cons_iff.mp hy
    obtain ⟨w, rfl, rfl⟩ := List.map_eq_singleton_iff.mp hz
    simpa only [R.points] using h u v w hxs

theorem Extended.canonical_map (R : Extended P m) (vs : List (Fin n)) :
    CanonicalHexagon R.input (vs.map R.embed) ↔ CanonicalHexagon P vs := by
  have hSet : pts R.input (vs.map R.embed).toFinset = pts P vs.toFinset := by
    rw [R.map_toFinset, R.pts_map]
  constructor
  · rintro ⟨b, tail, hForm, hLen, hCcw, hConvex, hMin⟩
    cases vs with
    | nil => simp at hForm
    | cons a rest =>
      obtain ⟨hHead, hTail⟩ := List.cons.inj hForm
      subst b
      subst tail
      refine ⟨a, rest, rfl, by simpa using hLen, (R.ccw_map _).mp hCcw, hSet ▸ hConvex, ?_⟩
      intro v hv
      have h := hMin (R.embed v) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa only [R.points] using h
  · rintro ⟨a, rest, rfl, hLen, hCcw, hConvex, hMin⟩
    refine ⟨R.embed a, rest.map R.embed, rfl, by simpa using hLen,
      (R.ccw_map _).mpr hCcw, hSet.symm ▸ hConvex, ?_⟩
    intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    simpa only [R.points] using hMin b hb

theorem Extended.restrict_canonical {N : Type*} (R : Extended P m) (D : LabeledDAG N (Fin m))
    (hRep : D.Represents (CanonicalHexagon R.input)) :
    (D.restrict R.embed).Represents (CanonicalHexagon P) := by
  intro vs
  exact (D.spells_restrict_iff R.embed vs).trans ((hRep _).trans (R.canonical_map vs))

private theorem word_preimage {A B : Type*} (f : A ↪ B) (vs : List B)
    (h : ∀ b ∈ vs, ∃ a, f a = b) : ∃ xs : List A, xs.map f = vs := by
  induction vs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
    obtain ⟨a, ha⟩ := h b List.mem_cons_self
    obtain ⟨xs, hxs⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨a :: xs, by simp [ha, hxs]⟩

theorem Extended.restrict_any_order {N : Type*} (R : Extended P m) (D : LabeledDAG N (Fin m))
    (hRep : RepresentsHexagonSets R.input D) :
    RepresentsHexagonSets P (D.restrict R.embed) := by
  constructor
  · intro vs h
    obtain ⟨hNo, hLen, hConvex⟩ := hRep.sound _ ((D.spells_restrict_iff R.embed vs).mp h)
    rw [R.map_toFinset, R.pts_map] at hConvex
    exact ⟨List.Nodup.of_map _ hNo, by simpa using hLen, hConvex⟩
  · intro S hCard hConvex
    have hBig : InConvexPosition (pts R.input (S.map R.embed)) := by rwa [R.pts_map]
    obtain ⟨vs, hv, he⟩ := hRep.complete _ (by simpa using hCard) hBig
    have hMem (v : Fin m) (hV : v ∈ vs) : ∃ a, R.embed a = v := by
      have h : v ∈ vs.toFinset := List.mem_toFinset.mpr hV
      rw [he] at h
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
      exact ⟨a, ha⟩
    obtain ⟨xs, rfl⟩ := word_preimage R.embed vs hMem
    rw [R.map_toFinset] at he
    exact ⟨xs, (D.spells_restrict_iff R.embed xs).mpr hv, Finset.map_injective _ he⟩

end ConvexLean.InputPadding

namespace ConvexLean.HexagonCoordinates

open PathRepresentation (LabeledDAG)
open InputPadding

theorem exists_canonical_labeled_lower_bound_padded (m padding : ℕ) :
    ∃ P : Input (6 * (2 * m) + padding), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (6 * (2 * m) + padding))),
        D.Represents (CanonicalHexagon P) → m ^ 3 ≤ Fintype.card {v : N // (D.label v).isSome} := by
  obtain ⟨P, hGP, hLower⟩ := exists_canonical_labeled_lower_bound m
  let R := extend P hGP padding
  refine ⟨R.input, R.generalPosition, ?_⟩
  intro N _ D hRep
  exact (hLower N (D.restrict R.embed) (R.restrict_canonical D hRep)).trans (D.restrict_labeled_le R.embed)

theorem exists_permutation_hexagon_lower_bound_padded (m padding : ℕ) :
    ∃ P : Input (6 * (2 * m) + padding), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (6 * (2 * m) + padding))),
        RepresentsHexagonSets P D → m ^ 3 ≤ 720 * Fintype.card {v : N // (D.label v).isSome} := by
  obtain ⟨P, hGP, hLower⟩ := exists_permutation_hexagon_lower_bound m
  let R := extend P hGP padding
  refine ⟨R.input, R.generalPosition, ?_⟩
  intro N _ D hRep
  exact (hLower N (D.restrict R.embed) (R.restrict_any_order D hRep)).trans
    (Nat.mul_le_mul_left _ (D.restrict_labeled_le R.embed))

theorem exists_permutation_hexagon_lower_bound_any_size (n : ℕ) :
    ∃ P : Input n, Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin n)),
        RepresentsHexagonSets P D → (n / 12) ^ 3 ≤ 720 * Fintype.card {v : N // (D.label v).isSome} := by
  have h := exists_permutation_hexagon_lower_bound_padded (n / 12) (n % 12)
  have he : 6 * (2 * (n / 12)) + n % 12 = n := by
    have hDiv := Nat.div_add_mod n 12
    omega
  rwa [he] at h

end ConvexLean.HexagonCoordinates
