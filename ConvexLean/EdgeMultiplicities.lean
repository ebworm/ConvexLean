import ConvexLean.ChainFamilies

/-! Each chain contributes exactly its middle edges, and the multiplicity of
one such edge is bounded by the greatest finite-mark depth. -/

namespace ConvexLean.CrossingBound

open scoped BigOperators List
open ChainReplacement (Increasing key_lt_key)
open Directions (edgeSlope)

variable {n m D h : ℕ} {P : Input n}

def internalEdges (es : List (Edge n)) : List (Edge n) := (es.drop 1).take (es.length - 2)

theorem internalEdges_sublist (es : List (Edge n)) : internalEdges es <+ es :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem internalEdges_length (es : List (Edge n)) : (internalEdges es).length = es.length - 2 := by
  simp [internalEdges, List.length_take, List.length_drop, Nat.min_eq_left (show es.length - 2 ≤ es.length - 1 by omega)]

theorem internalEdges_nodup {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es) :
    (internalEdges es).Nodup := by
  have he : es.Nodup := by
    change es.Pairwise (fun a b => a ≠ b)
    apply h.ordered.imp
    intro a b hlt heq
    subst b
    exact lt_irrefl _ hlt
  exact he.sublist (internalEdges_sublist es)

noncomputable def ChainFamily.uses (F : ChainFamily P m) (e : Edge n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => e ∈ internalEdges (F.edges i)

theorem ChainFamily.mem_uses (F : ChainFamily P m) {i : Fin m} {e : Edge n} :
    i ∈ F.uses e ↔ e ∈ internalEdges (F.edges i) := by
  classical
  simp [ChainFamily.uses]

theorem ChainFamily.uses_mem_edges (F : ChainFamily P m) (e : Edge n) (i : Fin m) (hi : i ∈ F.uses e) :
    e ∈ F.edges i := (internalEdges_sublist (F.edges i)).subset (F.mem_uses.mp hi)

private theorem previous_edge {s : Fin n} {xs : List (Fin n)} {e : Edge n} (he : e ∈ (trail s xs).drop 1) :
    ∃ u, [(u, e.1), e] <+ trail s xs := by
  induction xs generalizing s with
  | nil => simp [trail] at he
  | cons a as ih =>
    cases as with
    | nil => simp [trail] at he
    | cons b bs =>
      change e ∈ (a, b) :: trail b bs at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨s, (List.nil_sublist _).cons_cons _ |>.cons_cons _⟩
      · obtain ⟨u, hU⟩ := ih (s := a) he
        exact ⟨u, hU.cons _⟩

theorem ChainFamily.uses_incident (F : ChainFamily P m) {e : Edge n} {i : Fin m} (hi : i ∈ F.uses e) :
    ∃ u, Incident (F.edges i) u e.1 e.2 ∧ edgeSlope P (u, e.1) < edgeSlope P e := by
  have h := F.increasing i
  have he := (List.take_sublist _ _).subset (F.mem_uses.mp hi)
  rw [← (path_trail h.path).1] at he
  obtain ⟨u, hU⟩ := previous_edge he
  rw [(path_trail h.path).1] at hU
  have hOrd := h.ordered.sublist hU
  exact ⟨u, ⟨hU.subset (by simp), hU.subset (by simp)⟩,
    key_lt_key.mp ((List.pairwise_cons.mp hOrd).1 e (by simp))⟩

theorem ChainFamily.edge_multiplicity_le (F : ChainFamily P m) (hDepth : F.GapDepthAtMost D) (e : Edge n) :
    (F.uses e).card ≤ D := by
  classical
  by_cases hn : (F.uses e).Nonempty
  · let s := F.uses e
    have hInc (i : ↥s) := F.uses_incident (e := e) i.property
    choose u hu huv using hInc
    let k : Finset ↥s := Finset.univ
    have hk : k.Nonempty := by
      obtain ⟨i, hi⟩ := hn
      exact ⟨⟨i, hi⟩, Finset.mem_univ _⟩
    have hSlopeEnds (i : ↥s) : edgeSlope P (u i, e.1) ∈ pairSlopes P ∧ edgeSlope P e ∈ pairSlopes P := by
      have hLeft := (F.increasing i.val).rightward (u i, e.1) (hu i).1
      have hRight := (F.increasing i.val).rightward e (hu i).2
      exact ⟨edgeSlope_mem_pairSlopes (fun h => hLeft.ne (congrArg (fun v => (P.pt v).1) h)),
        edgeSlope_mem_pairSlopes (fun h => hRight.ne (congrArg (fun v => (P.pt v).1) h))⟩
    obtain ⟨t, ht, hContain⟩ := common_gap_midpoint hk (pairSlopes P)
      (fun i => edgeSlope P (u i, e.1)) (fun _ => edgeSlope P e) (fun i _ => hSlopeEnds i)
      (fun i _ _ _ => huv i)
    have hSub : s ⊆ F.cover e.1 t := by
      intro i hi
      let j : ↥s := ⟨i, hi⟩
      exact F.mem_cover.mpr ⟨u j, e.2, hu j, hContain j (Finset.mem_univ _)⟩
    exact (Finset.card_le_card hSub).trans (hDepth e.1 t ht)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem ChainFamily.total_multiplicity (F : ChainFamily P m) (hLen : ∀ i, (F.edges i).length = h) :
    (∑ e : Edge n, (F.uses e).card) = (h - 2) * m := by
  classical
  have hSet (i : Fin m) :
      (Finset.univ.filter fun e : Edge n => e ∈ internalEdges (F.edges i)) = (internalEdges (F.edges i)).toFinset := by
    ext e
    simp
  calc
    _ = ∑ e : Edge n, ∑ i : Fin m, if e ∈ internalEdges (F.edges i) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [ChainFamily.uses]
    _ = ∑ i : Fin m, ∑ e : Edge n, if e ∈ internalEdges (F.edges i) then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin m, (h - 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hSet,
        List.toFinset_card_of_nodup (internalEdges_nodup (F.increasing i)), internalEdges_length, hLen]
    _ = _ := by simp [Nat.mul_comm]

theorem ChainFamily.some_gap_hit (F : ChainFamily P m) {i : Fin m} (hLen : 2 ≤ (F.edges i).length) :
    ∃ p t, GapMidpoint (pairSlopes P) t ∧ i ∈ F.cover p t := by
  have h := F.increasing i
  have hNonempty : (F.edges i).drop 1 ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [List.length_drop, List.length_nil] at hl
    omega
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hNonempty
  rw [← (path_trail h.path).1] at he
  obtain ⟨u, hU⟩ := previous_edge he
  rw [(path_trail h.path).1] at hU
  have hOrd := h.ordered.sublist hU
  have hLt := key_lt_key.mp ((List.pairwise_cons.mp hOrd).1 e (by simp))
  have hu : (u, e.1) ∈ F.edges i := hU.subset (by simp)
  have he' : e ∈ F.edges i := hU.subset (by simp)
  have hR := h.rightward e he'
  have hL := h.rightward (u, e.1) hu
  obtain ⟨t, ht, hUp, hLo⟩ := gap_midpoint_between (pairSlopes P)
    (edgeSlope_mem_pairSlopes (fun heq => hL.ne (congrArg (fun v => (P.pt v).1) heq)))
    (edgeSlope_mem_pairSlopes (fun heq => hR.ne (congrArg (fun v => (P.pt v).1) heq))) hLt
  exact ⟨e.1, t, ht, F.mem_cover.mpr ⟨u, e.2, ⟨hu, he'⟩, hUp, hLo⟩⟩

noncomputable def gapValues (S : Finset ℝ) : Finset ℝ := by
  classical
  exact ((S ×ˢ S).filter (fun ab => ab.1 < ab.2 ∧ ∀ c ∈ S, ¬ (ab.1 < c ∧ c < ab.2))).image
    fun ab => (ab.1 + ab.2) / 2

theorem mem_gapValues {S : Finset ℝ} {t : ℝ} : t ∈ gapValues S ↔ GapMidpoint S t := by
  classical
  constructor
  · intro ht
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hab, hGap⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨a, ha, b, hb, hGap.1, hGap.2, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, hGap, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hGap⟩, rfl⟩

theorem ChainFamily.exists_max_gap_depth (F : ChainFamily P m) (hm : 0 < m)
    (hLength : ∀ i, 2 ≤ (F.edges i).length) :
    ∃ p t, GapMidpoint (pairSlopes P) t ∧ 0 < (F.cover p t).card ∧
      F.GapDepthAtMost (F.cover p t).card := by
  classical
  let marks : Finset (Fin n × ℝ) := Finset.univ ×ˢ gapValues (pairSlopes P)
  have hm' {p : Fin n} {t : ℝ} : (p, t) ∈ marks ↔ GapMidpoint (pairSlopes P) t := by
    simp [marks, mem_gapValues]
  let i : Fin m := ⟨0, hm⟩
  obtain ⟨p, t, ht, hHit⟩ := F.some_gap_hit (hLength i)
  obtain ⟨⟨q, u⟩, hu, hMax⟩ := marks.exists_max_image (fun x => (F.cover x.1 x.2).card) ⟨(p, t), hm'.mpr ht⟩
  have hPositive := (Finset.card_pos.mpr ⟨i, hHit⟩).trans_le (hMax (p, t) (hm'.mpr ht))
  exact ⟨q, u, hm'.mp hu, hPositive, fun r v hv => hMax (r, v) (hm'.mpr hv)⟩

end ConvexLean.CrossingBound
