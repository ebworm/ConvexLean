import ConvexLean.AnchorCrossLower
import ConvexLean.PolygonCliqueGeometry
import ConvexLean.PolygonFanWords

/-! Shared middle vertices force a representation-size lower bound for dense visibility graphs. -/

noncomputable section

namespace ConvexLean.PolygonDenseLower

open AnchorArc DyadicWitnesses PathRepresentation PolygonVisibility
open Projection (RightVertex terrainPoint Angular indices)
open scoped List

variable {n H : ℕ} {P : Input n} {R : Set Point}

private theorem pairs_from_members {V : Type*} {r : V → V → Prop}
    (hs : Symmetric r) {xs : List V} (h : xs.Pairwise r) {a b : V}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : r a b := by
  induction xs with
  | nil => simp at ha
  | cons x tail ih =>
    obtain ⟨atHead,atTail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | hA
    · rcases List.mem_cons.mp hb with rfl | hB
      · exact (hne rfl).elim
      · exact atHead b hB
    · rcases List.mem_cons.mp hb with rfl | hB
      · exact hs (atHead a hA)
      · exact ih atTail hA hB

theorem visibilityWord_clique (hClosed : IsClosed R) (hFront : ∀ v, P.pt v ∈ frontier R)
    {word : List (Fin n)} (h : CanonicalVisibilityWord P R word) : VisibleClique R P word.toFinset := by
  rcases h with rfl | ⟨p,qs,rfl,hSee,hPair⟩
  · simp [VisibleClique]
  · have hSelf (v : Fin n) : Sees R (P.pt v) (P.pt v) := by
      rw [Sees,segment_same]
      exact Set.singleton_subset_iff.mpr (hClosed.closure_eq ▸ frontier_subset_closure (hFront v))
    have hSymm : Symmetric (fun a b : RightVertex P p => Sees R (P.pt a.val) (P.pt b.val)) := by
      intro a b hab
      change segment ℝ (P.pt b.val) (P.pt a.val) ⊆ R
      rw [segment_symm]
      exact hab
    intro a ha b hb
    rw [List.mem_toFinset,List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hSelf _
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact hSee v hv
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      rw [Sees,segment_symm]
      exact hSee v hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      by_cases he : u = v
      · exact he ▸ hSelf u.val
      · exact pairs_from_members hSymm (hPair.imp fun hh => hh.2) hu hv he

theorem visibilityWord_sound (hGP : Projection.GeneralPosition P)
    (hFront : ∀ v, P.pt v ∈ frontier R) (hCompact : IsCompact R)
    (hExterior : IsPreconnected Rᶜ) {word : List (Fin n)} (h : CanonicalVisibilityWord P R word) :
    CCW P word ∧ IsEmptyHull P word.toFinset := by
  have hClique := visibilityWord_clique hCompact.isClosed hFront h
  have hEmpty := ((compact_clique_iff_empty_convex_contained hGP hFront hCompact hExterior).mp hClique).1.2
  refine ⟨?_,hEmpty⟩
  rcases h with rfl | ⟨p,qs,rfl,_,hPair⟩
  · intro a b c hSub
    simp at hSub
  · have hAng : Angular qs := hPair.imp fun h => h.1
    exact Projection.clique_ccw (Projection.clique_of_empty_hull hGP hAng hEmpty)

theorem canonical_of_ccw_clique {p : Fin n} {xs : List (Fin n)}
    (hLeft : ∀ v ∈ xs, (P.pt p).1 < (P.pt v).1) (hCCW : CCW P (p :: xs))
    (hClique : VisibleClique R P (p :: xs).toFinset) : CanonicalVisibilityWord P R (p :: xs) := by
  let qs : List (RightVertex P p) := xs.attach.map fun v => ⟨v.val,hLeft _ v.property⟩
  have hEq : indices qs = xs := by simp [qs,List.map_map,Function.comp_def]
  have hMem (v : RightVertex P p) (hv : v ∈ qs) : v.val ∈ (p :: xs).toFinset := by
    rw [List.mem_toFinset,List.mem_cons,← hEq]
    exact Or.inr (List.mem_map_of_mem hv)
  refine Or.inr ⟨p,qs,congrArg (List.cons p) hEq.symm,?_,?_⟩
  · exact fun v hv => hClique p (by simp) v.val (hMem v hv)
  · apply List.pairwise_iff_forall_sublist.mpr
    intro a b hab
    have hSub := (hab.map (fun v : RightVertex P p => v.val)).cons_cons p
    rw [show List.map (fun v : RightVertex P p => v.val) qs = xs from hEq] at hSub
    have hA := List.Sublist.subset hab (show a ∈ [a,b] by simp)
    have hB := List.Sublist.subset hab (show b ∈ [a,b] by simp)
    exact ⟨(Projection.orient_anchor_pos_iff a.property b.property).mp (hCCW _ _ _ hSub),
      hClique _ (hMem a hA) _ (hMem b hB)⟩

variable {Q : Input (4 * 2 ^ H)}

theorem witness_visible_word (M : CrossAnchorModel H Q) (i : TerrainVertex H) (w : Witness H)
    (hHull : convexHull ℝ (pts Q (witnessWord i w).toFinset) ⊆ R) :
    CanonicalVisibilityWord Q R (witnessWord i w) := by
  obtain ⟨hCCW,_⟩ := witnessWord_empty M i w
  have hClique : VisibleClique R Q (witnessWord i w).toFinset := by
    intro a ha b hb z hz
    exact hHull (segment_subset_convexHull (show Q.pt a ∈ pts Q _ from ⟨a,ha,rfl⟩)
      (show Q.pt b ∈ pts Q _ from ⟨b,hb,rfl⟩) hz)
  have hHead : witnessWord i w = siteName H (.inr (i,0)) :: (witnessWord i w).tail := rfl
  rw [hHead] at hCCW hClique ⊢
  exact canonical_of_ccw_clique (witnessWord_leftmost M i w) hCCW hClique

/-- Any method realizing the canonical visibility language must pay at each shared middle state.
The count applies to labeled vertices even when a word has several accepting paths. -/
theorem canonical_visibility_lower_bound (M : CrossAnchorModel H Q)
    (hFront : ∀ v, Q.pt v ∈ frontier R) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hHull : ∀ i w, convexHull ℝ (pts Q (witnessWord i w).toFinset) ⊆ R)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H)))
    (hRep : D.Represents (CanonicalVisibilityWord Q R)) :
    ((2 : ℝ)^H)*(((H-6 : ℕ) : ℝ)*((2 : ℝ)^(H-7)/20)) ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) :=
  crossAnchor_emissions M D (fun i w => (hRep _).mpr (witness_visible_word M i w (hHull i w)))
    (fun _ hw => visibilityWord_sound M.generalPosition hFront hCompact hExterior ((hRep _).mp hw))

abbrev Edges (P : Input n) (R : Set Point) :=
  {e : Fin n × Fin n // (P.pt e.1).1 < (P.pt e.2).1 ∧ Sees R (P.pt e.1) (P.pt e.2)}

noncomputable instance (P : Input n) (R : Set Point) : Fintype (Edges P R) := by
  unfold Edges
  classical
  infer_instance

theorem edges_upper (P : Input n) (R : Set Point) : Fintype.card (Edges P R) ≤ n^2 := by
  simpa [Fintype.card_prod,pow_two] using
    Fintype.card_le_of_injective (fun e : Edges P R => (e : Fin n × Fin n)) Subtype.val_injective

theorem edges_lower
    (hCross : ∀ (i : TerrainVertex H) (role : Fin 3) (j : TerrainVertex H),
      (Q.pt (siteName H (.inr (i,role)))).1 < (Q.pt (siteName H (.inl j))).1 ∧
        Sees R (Q.pt (siteName H (.inr (i,role)))) (Q.pt (siteName H (.inl j)))) :
    3*(2^H)^2 ≤ Fintype.card (Edges Q R) := by
  let encode (x : (TerrainVertex H × Fin 3) × TerrainVertex H) : Edges Q R :=
    ⟨(siteName H (.inr x.1),siteName H (.inl x.2)),hCross x.1.1 x.1.2 x.2⟩
  have hInj : Function.Injective encode := by
    intro a b he
    have h := Prod.mk.inj (congrArg Subtype.val he)
    exact Prod.ext (Sum.inr.inj ((siteName H).injective h.1))
      (Sum.inl.inj ((siteName H).injective h.2))
  have h := Fintype.card_le_of_injective encode hInj
  simpa only [Fintype.card_prod,TerrainVertex,Fintype.card_fin,pow_two,mul_assoc,mul_left_comm,mul_comm] using h

theorem canonical_visibility_edge_log_lower_bound (M : CrossAnchorModel H Q) (hH : 12 ≤ H)
    (hFront : ∀ v, Q.pt v ∈ frontier R) (hCompact : IsCompact R) (hExterior : IsPreconnected Rᶜ)
    (hHull : ∀ i w, convexHull ℝ (pts Q (witnessWord i w).toFinset) ⊆ R)
    {N : Type*} [Fintype N] (D : LabeledDAG N (Fin (4 * 2 ^ H)))
    (hRep : D.Represents (CanonicalVisibilityWord Q R)) :
    (Fintype.card (Edges Q R) : ℝ) * ((4*2^H : ℕ).log2 : ℝ) / 163840 ≤
      (Fintype.card {v : N // (D.label v).isSome} : ℝ) := by
  have hLog : (4*2^H : ℕ).log2 = H+2 := by
    rw [show (4*2^H : ℕ) = 2^(H+2) by rw [pow_add]; norm_num [Nat.mul_comm],Nat.log2_two_pow]
  have hPow : (2 : ℝ)^(H-7) = (2 : ℝ)^H/128 := by
    apply (eq_div_iff (by norm_num)).mpr
    rw [show (128 : ℝ) = (2 : ℝ)^(7 : ℕ) by norm_num,← pow_add]
    congr 1
    omega
  have hFactor : ((H+2 : ℕ) : ℝ) ≤ 4*((H-6 : ℕ) : ℝ) := by
    exact_mod_cast (show H+2 ≤ 4*(H-6) by omega)
  have hEdge : (Fintype.card (Edges Q R) : ℝ) ≤ (4*(2 : ℝ)^H)^2 := by
    exact_mod_cast edges_upper Q R
  have hCount := canonical_visibility_lower_bound M hFront hCompact hExterior hHull D hRep
  rw [hLog]
  calc
    _ ≤ (4*(2 : ℝ)^H)^2*((H+2 : ℕ) : ℝ)/163840 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEdge (by positivity)) (by norm_num)
    _ ≤ ((2 : ℝ)^H)*(((H-6 : ℕ) : ℝ)*((2 : ℝ)^(H-7)/20)) := by
      rw [hPow]
      have hh := mul_le_mul_of_nonneg_right hFactor (sq_nonneg ((2 : ℝ)^H))
      nlinarith only [hh]
    _ ≤ _ := hCount

end ConvexLean.PolygonDenseLower
