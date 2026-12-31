import ConvexLean.HexagonLowerBound
import ConvexLean.HexagonPermutations

namespace ConvexLean.HexagonCoordinates

open PathRepresentation (LabeledDAG)
open PathRepresentation.Hexagons (Letter GroupOrder orderedWord orderedTight indexAt)

noncomputable section

def orderedSites {K : ℕ} (order : GroupOrder) (u : Fin 6 → Fin K) : List (Fin (6 * K)) :=
  (List.finRange 6).map fun i => siteEquiv K (order i, u (order i))

theorem orderedSites_decode {K : ℕ} (order : GroupOrder) (u : Fin 6 → Fin K) :
    (orderedSites order u).map (decode K) = orderedWord order (fun g => (u g).val) := by
  simp [orderedSites, orderedWord, List.map_map, Function.comp_def, decode_site] <;> rfl

theorem mem_orderedSites {K : ℕ} (order : GroupOrder) (u : Fin 6 → Fin K) {v : Fin (6 * K)} :
    v ∈ orderedSites order u ↔ ∃ g, siteEquiv K (g, u g) = v := by
  unfold orderedSites
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨order i, rfl⟩
  · rintro ⟨g, rfl⟩
    exact List.mem_map.mpr ⟨order.symm g, List.mem_finRange _, by simp⟩

theorem orderedSites_set {K : ℕ} (order : GroupOrder) (u : Fin 6 → Fin K) :
    (orderedSites order u).toFinset = (canonicalList u).toFinset := by
  ext v
  rw [List.mem_toFinset, List.mem_toFinset, mem_orderedSites]
  constructor
  · rintro ⟨g, rfl⟩
    exact site_mem_canonicalList u g
  · intro hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨canonicalGroup i, rfl⟩

private theorem bounded_orderedWord {K : ℕ} {order : GroupOrder} {a : Fin 6 → ℕ} {vs : List (Fin (6 * K))}
    (h : vs.map (decode K) = orderedWord order a) (g : Fin 6) : a g < K := by
  have hIn : (g, a g) ∈ orderedWord order a := by
    unfold orderedWord
    exact List.mem_map.mpr ⟨order.symm g, List.mem_finRange (order.symm g), by simp⟩
  rw [← h] at hIn
  obtain ⟨v, _, hv⟩ := List.mem_map.mp hIn
  have he := congrArg (fun x : Letter => x.2) hv
  change (decode K v).2 = a g at he
  rw [← he]
  exact decode_index_lt v

private theorem map_inj {X Y : Type*} {f : X → Y} (hf : Function.Injective f) : Function.Injective (List.map f) := by
  intro xs ys he
  induction xs generalizing ys with
  | nil => simpa using he.symm
  | cons a as ih =>
    cases ys with
    | nil => simp at he
    | cons b bs =>
      obtain ⟨he₁, he₂⟩ := List.cons.inj he
      exact congrArg₂ List.cons (hf he₁) (ih he₂)

theorem Model.permutation_sound {N : Type*} {K : ℕ} {δ : ℝ} {P : Input (6 * K)} (M : Model K δ P)
    (hs : Stable K δ) (hd : 0 < δ) (D : LabeledDAG N (Fin (6 * K)))
    (hD : ∀ vs, D.Spells vs → InConvexPosition (pts P vs.toFinset)) :
    PathRepresentation.Hexagons.PermutationSound (D.relabel (decode K)) := by
  intro order a hPath
  obtain ⟨vs, hSpell, hMap⟩ := (D.spells_relabel (decode K)).mp hPath
  let u (g : Fin 6) : Fin K := ⟨a g, bounded_orderedWord hMap g⟩
  have hVs : vs = orderedSites order u :=
    map_inj (decode_injective K) (hMap.trans (orderedSites_decode order u).symm)
  have hConvex := hD vs hSpell
  rw [hVs, orderedSites_set] at hConvex
  have hFits := (M.convex_iff hs hd u).mp hConvex
  exact ⟨hFits 0, hFits 1, hFits 2⟩

def tightIndices {m : ℕ} (i j k : Fin m) (g : Fin 6) : Fin (2 * m) :=
  ⟨indexAt (i, j, k) g, by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    fin_cases g <;> simp [indexAt] <;> omega⟩

theorem tightIndices_fits {m : ℕ} (i j k : Fin m) : fits (tightIndices i j k) := by
  intro g
  fin_cases g <;> exact le_rfl

theorem Model.permutation_complete {N : Type*} {m : ℕ} {δ : ℝ} {P : Input (6 * (2 * m))}
    (M : Model (2 * m) δ P) (hs : Stable (2 * m) δ) (hd : 0 < δ) (D : LabeledDAG N (Fin (6 * (2 * m))))
    (hD : ∀ u : Fin 6 → Fin (2 * m), InConvexPosition (pts P (canonicalList u).toFinset) →
      ∃ order : GroupOrder, D.Spells (orderedSites order u)) :
    PathRepresentation.Hexagons.PermutationComplete (D.relabel (decode (2 * m))) m := by
  intro i j k
  let u := tightIndices i j k
  obtain ⟨order, h⟩ := hD u (M.good_convex hs hd (tightIndices_fits i j k))
  exact ⟨order, (D.spells_relabel (decode _)).mpr ⟨orderedSites order u, h, orderedSites_decode order u⟩⟩

private theorem canonicalList_nodup {K : ℕ} (u : Fin 6 → Fin K) : (canonicalList u).Nodup := by
  have hi : Function.Injective canonicalGroup := by unfold Function.Injective; decide
  apply (List.nodup_finRange 6).map
  intro a b he
  exact hi (congrArg Prod.fst ((siteEquiv K).injective he))

theorem of_sameSite_set {K : ℕ} (u : Fin 6 → Fin K) (vs : List (Fin (6 * K)))
    (hSet : vs.toFinset = (canonicalList u).toFinset) (hLen : vs.length = 6) (hNodup : vs.Nodup) :
    ∃ order : GroupOrder, vs = orderedSites order u := by
  classical
  have hIndex (i : Fin 6) : i.val < vs.length := hLen.symm ▸ i.isLt
  let getSite (i : Fin 6) : Fin (6 * K) := vs[i.val]'(hIndex i)
  let atGroup (i : Fin 6) : Fin 6 := (decode K (getSite i)).1
  have hIdentify (i : Fin 6) : getSite i = siteEquiv K (atGroup i, u (atGroup i)) := by
    have hmem : getSite i ∈ vs.toFinset := List.mem_toFinset.mpr (List.getElem_mem (hIndex i))
    rw [hSet, List.mem_toFinset] at hmem
    obtain ⟨j, _, he⟩ := List.mem_map.mp hmem
    have hGroup : atGroup i = canonicalGroup j := by
      change (decode K (getSite i)).1 = _
      rw [← he, sites, decode_site]
    rw [hGroup, ← he]
    rfl
  have hInjective : Function.Injective atGroup := by
    intro i j hEq
    have he : getSite i = getSite j := (hIdentify i).trans (by rw [hEq, ← hIdentify j])
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (List.pairwise_iff_getElem.mp hNodup i.val j.val (hIndex i) (hIndex j) h) he
    · exact (List.pairwise_iff_getElem.mp hNodup j.val i.val (hIndex j) (hIndex i) h) he.symm
  let order : GroupOrder := Equiv.ofBijective atGroup ⟨hInjective, Finite.surjective_of_injective hInjective⟩
  refine ⟨order, ?_⟩
  apply List.ext_getElem
  · simp [orderedSites, hLen]
  · intro i hI hJ
    have hi : i < 6 := hLen ▸ hI
    simp only [orderedSites, List.getElem_map, List.getElem_finRange]
    exact hIdentify (⟨i, hi⟩ : Fin 6)

structure RepresentsHexagonSets {n : ℕ} {N : Type*} (P : Input n) (D : LabeledDAG N (Fin n)) : Prop where
  sound : ∀ vs, D.Spells vs → vs.Nodup ∧ vs.length = 6 ∧ InConvexPosition (pts P vs.toFinset)
  complete : ∀ S : Finset (Fin n), S.card = 6 → InConvexPosition (pts P S) →
    ∃ vs, D.Spells vs ∧ vs.toFinset = S

theorem exists_permutation_hexagon_lower_bound (m : ℕ) :
    ∃ P : Input (6 * (2 * m)), Projection.GeneralPosition P ∧
      ∀ (N : Type) [Fintype N] (D : LabeledDAG N (Fin (6 * (2 * m)))),
        RepresentsHexagonSets P D → m ^ 3 ≤ 720 * Fintype.card {v : N // (D.label v).isSome} := by
  obtain ⟨δ, hd, hs, P, M⟩ := exists_model (2 * m)
  refine ⟨P, M.generalPosition, ?_⟩
  intro N _ D hRep
  have hSound := M.permutation_sound hs hd D (fun vs h => (hRep.sound vs h).2.2)
  have hComplete := M.permutation_complete hs hd D (fun u hConvex => by
    have hcard : (canonicalList u).toFinset.card = 6 := by
      rw [List.toFinset_card_of_nodup (canonicalList_nodup u), canonicalList_length]
    obtain ⟨vs, hv, hSet⟩ := hRep.complete _ hcard hConvex
    obtain ⟨hNodup, hLen, _⟩ := hRep.sound vs hv
    obtain ⟨order, he⟩ := of_sameSite_set u vs hSet hLen hNodup
    exact ⟨order, he ▸ hv⟩)
  have hBound := PathRepresentation.Hexagons.permutation_lower_bound _ m hSound hComplete
  let e : {v : N // ((D.relabel (decode (2 * m))).label v).isSome} ≃ {v : N // (D.label v).isSome} :=
    { toFun := fun v => ⟨v.val, by simpa [LabeledDAG.relabel] using v.property⟩
      invFun := fun v => ⟨v.val, by simpa [LabeledDAG.relabel] using v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rwa [Fintype.card_congr e] at hBound

end
end ConvexLean.HexagonCoordinates
