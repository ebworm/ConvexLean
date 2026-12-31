import ConvexLean.HexagonModel
import ConvexLean.HexagonRepresentation
import ConvexLean.RelabelDAG

namespace ConvexLean.HexagonCoordinates

open PathRepresentation (LabeledDAG)
open PathRepresentation.Hexagons (Letter word tight)

noncomputable section

def decode (K : ℕ) (v : Fin (6 * K)) : Letter :=
  let x := (siteEquiv K).symm v
  (x.1, x.2.val)

theorem decode_site {K : ℕ} (p : Fin 6 × Fin K) : decode K (siteEquiv K p) = (p.1, p.2.val) := by
  simp [decode]

theorem decode_injective (K : ℕ) : Function.Injective (decode K) := by
  intro u v h
  apply (siteEquiv K).symm.injective
  have hFirst := congrArg (fun x : Letter => x.1) h
  have hSecond := congrArg (fun x : Letter => x.2) h
  exact Prod.ext hFirst (Fin.ext hSecond)

theorem decode_index_lt {K : ℕ} (v : Fin (6 * K)) : (decode K v).2 < K :=
  ((siteEquiv K).symm v).2.isLt

theorem canonicalList_decode {K : ℕ} (u : Fin 6 → Fin K) :
    (canonicalList u).map (decode K) = word (u 0).val (u 1).val (u 2).val (u 3).val (u 4).val (u 5).val := by
  change [decode K (sites u 0), decode K (sites u 1), decode K (sites u 2), decode K (sites u 3),
    decode K (sites u 4), decode K (sites u 5)] = _
  simp only [sites, decode_site]
  rfl

def CanonicalHexagon {n : ℕ} (P : Input n) (vs : List (Fin n)) : Prop :=
  ∃ a tail, vs = a :: tail ∧ tail.length = 5 ∧ CCW P vs ∧ InConvexPosition (pts P vs.toFinset) ∧
    ∀ b ∈ tail, (P.pt a).1 < (P.pt b).1

theorem Model.accepts_good_hexagon {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) {indices : Fin 6 → Fin K} (hFit : fits indices) :
    CanonicalHexagon P (canonicalList indices) := by
  refine ⟨sites indices 0, [sites indices 1, sites indices 2, sites indices 3, sites indices 4, sites indices 5],
    rfl, rfl, M.canonical_ccw hs hd hFit, M.good_convex hs hd hFit, ?_⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact M.leftmost_group 5 (by decide) _ _
  · exact M.leftmost_group 0 (by decide) _ _
  · exact M.leftmost_group 3 (by decide) _ _
  · exact M.leftmost_group 1 (by decide) _ _
  · exact M.leftmost_group 4 (by decide) _ _

def groupIndices {K : ℕ} (i j k l r s : Fin K) (g : Fin 6) : Fin K :=
  match g.val with
  | 0 => i
  | 1 => j
  | 2 => k
  | 3 => l
  | 4 => r
  | _ => s

theorem fits_groupIndices {K : ℕ} (i j k l r s : Fin K) : fits (groupIndices i j k l r s) ↔
    i.val + j.val ≤ l.val ∧ j.val + k.val ≤ r.val ∧ k.val + i.val ≤ s.val := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩ g
    fin_cases g
    · exact h₀
    · exact h₁
    · exact h₂

private theorem mapped_word_bounds {K : ℕ} {vs : List (Fin (6 * K))} {i j k l r s : ℕ}
    (h : vs.map (decode K) = word i j k l r s) : i < K ∧ j < K ∧ k < K ∧ l < K ∧ r < K ∧ s < K := by
  have bounded (x : Letter) (hx : x ∈ word i j k l r s) : x.2 < K := by
    rw [← h] at hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact decode_index_lt v
  simp only [word, PathRepresentation.Hexagons.beforeU, PathRepresentation.Hexagons.afterU, List.cons_append,
    List.nil_append] at bounded
  exact ⟨bounded (0, i) (by simp), bounded (1, j) (by simp), bounded (2, k) (by simp),
    bounded (3, l) (by simp), bounded (4, r) (by simp), bounded (5, s) (by simp)⟩

private theorem list_map_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f) : Function.Injective (List.map f) := by
  intro xs ys he
  induction xs generalizing ys with
  | nil => simpa using he.symm
  | cons a as ih =>
    cases ys with
    | nil => simp at he
    | cons b bs =>
      obtain ⟨he₁, he₂⟩ := List.cons.inj he
      exact congrArg₂ List.cons (hf he₁) (ih he₂)

theorem Model.abstract_sound {N : Type*} {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) (D : LabeledDAG N (Fin (6 * K)))
    (hD : ∀ vs, D.Spells vs → InConvexPosition (pts P vs.toFinset)) :
    PathRepresentation.Hexagons.Sound (D.relabel (decode K)) := by
  intro i j k l r s hSpell
  obtain ⟨vs, hPath, hRead⟩ := (D.spells_relabel (decode K)).mp hSpell
  obtain ⟨hi, hj, hk, hl, hr, hh⟩ := mapped_word_bounds hRead
  let u := groupIndices ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ ⟨r, hr⟩ ⟨s, hh⟩
  have he : vs = canonicalList u := list_map_injective (decode_injective K) (hRead.trans (canonicalList_decode u).symm)
  have hGeom := hD vs hPath
  rw [he] at hGeom
  exact (fits_groupIndices _ _ _ _ _ _).mp ((M.convex_iff hs hd u).mp hGeom)

theorem Model.tight_hexagon_spells {N : Type*} {m : ℕ} {δ : ℝ} {P : Input (6 * (2 * m))}
    (M : Model (2 * m) δ P) (hs : Stable (2 * m) δ) (hd : 0 < δ)
    (D : LabeledDAG N (Fin (6 * (2 * m)))) (hD : ∀ vs, CanonicalHexagon P vs → D.Spells vs)
    (i j k : Fin m) : (D.relabel (decode (2 * m))).Spells (tight i j k) := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  let u := groupIndices (K := 2 * m) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
    ⟨i.val + j.val, by omega⟩ ⟨j.val + k.val, by omega⟩ ⟨k.val + i.val, by omega⟩
  have hFit : fits u := (fits_groupIndices _ _ _ _ _ _).mpr ⟨le_rfl, le_rfl, le_rfl⟩
  exact (D.spells_relabel (decode _)).mpr ⟨canonicalList u, hD _ (M.accepts_good_hexagon hs hd hFit), canonicalList_decode u⟩

theorem exists_canonical_hexagon_lower_bound (m : ℕ) :
    ∃ P : Input (6 * (2 * m)), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (6 * (2 * m)))),
        D.Represents (CanonicalHexagon P) → m ^ 3 ≤ Fintype.card N := by
  obtain ⟨δ, hd, hs, P, M⟩ := exists_model (2 * m)
  refine ⟨P, M.generalPosition, ?_⟩
  intro N _ D hRep
  have hSound := M.abstract_sound hs hd D (fun vs hw => by
    obtain ⟨a, tail, hav, hLen, hCcw, hConvex, hAnch⟩ := (hRep vs).mp hw
    exact hConvex)
  have hComplete := M.tight_hexagon_spells hs hd D (fun vs hw => (hRep vs).mpr hw)
  exact PathRepresentation.Hexagons.canonical_lower_bound _ m hSound hComplete

theorem exists_canonical_labeled_lower_bound (m : ℕ) :
    ∃ P : Input (6 * (2 * m)), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (6 * (2 * m)))),
        D.Represents (CanonicalHexagon P) → m ^ 3 ≤ Fintype.card {v : N // (D.label v).isSome} := by
  obtain ⟨δ, hd, hs, P, M⟩ := exists_model (2 * m)
  refine ⟨P, M.generalPosition, ?_⟩
  intro N _ D hRep
  have hSound := M.abstract_sound hs hd D (fun vs hw => by
    obtain ⟨a, tail, hav, hLen, hCcw, hConvex, hAnch⟩ := (hRep vs).mp hw
    exact hConvex)
  have hComplete := M.tight_hexagon_spells hs hd D (fun vs hw => (hRep vs).mpr hw)
  let index (x : Fin m × Fin m × Fin m) : ℕ × ℕ × ℕ := (x.1, x.2.1, x.2.2)
  have hInj : Function.Injective index := by
    intro x y he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he))
      (Prod.ext (Fin.ext (congrArg (fun z => z.2.1) he)) (Fin.ext (congrArg (fun z => z.2.2) he)))
  obtain ⟨f, hf, hLab⟩ := PathRepresentation.Hexagons.tight_injection _ hSound index hInj
    (fun x => hComplete x.1 x.2.1 x.2.2)
  have hSome (x : Fin m × Fin m × Fin m) : (D.label (f x)).isSome = true := by
    have h := hLab x
    cases he : D.label (f x) with
    | none => simp [LabeledDAG.relabel, he] at h
    | some v => rfl
  let g (x : Fin m × Fin m × Fin m) : {v : N // (D.label v).isSome} := ⟨f x, hSome x⟩
  have hg : Function.Injective g := fun _ _ he => hf (congrArg Subtype.val he)
  simpa [Nat.pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective g hg

theorem exists_fixed_anchor_hexagon_lower_bound {m : ℕ} (k : Fin m) :
    ∃ (P : Input (6 * (2 * m))) (anchor : Fin (6 * (2 * m))),
      Projection.GeneralPosition P ∧
        ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (6 * (2 * m)))),
          D.Represents (fun vs => CanonicalHexagon P vs ∧ vs.head? = some anchor) → m ^ 2 ≤ Fintype.card N := by
  obtain ⟨δ, hd, hs, P, M⟩ := exists_model (2 * m)
  have hk := k.isLt
  let anchor := siteEquiv (2 * m) (2, ⟨k.val, by omega⟩)
  refine ⟨P, anchor, M.generalPosition, ?_⟩
  intro N _ D hRep
  have hSound := M.abstract_sound hs hd D (fun vs h => by
    obtain ⟨_, _, _, _, _, hConvex, _⟩ := ((hRep vs).mp h).1
    exact hConvex)
  apply PathRepresentation.Hexagons.fixed_anchor_lower_bound _ k hSound
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  let u := groupIndices (K := 2 * m) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩
    ⟨i.val + j.val, by omega⟩ ⟨j.val + k.val, by omega⟩ ⟨k.val + i.val, by omega⟩
  have hFit : fits u := (fits_groupIndices _ _ _ _ _ _).mpr ⟨le_rfl, le_rfl, le_rfl⟩
  have hSpells : D.Spells (canonicalList u) :=
    (hRep _).mpr ⟨M.accepts_good_hexagon hs hd hFit, rfl⟩
  exact (D.spells_relabel (decode _)).mpr ⟨canonicalList u, hSpells, canonicalList_decode u⟩

end
end ConvexLean.HexagonCoordinates
