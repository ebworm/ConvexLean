import ConvexLean.EmptyQuadIncidence
import ConvexLean.RayCut
import ConvexLean.TerrainBlockers

/-! Reduction of quadrilateral partner counts to full or bounded visibility
queries in the two projected terrains. -/

noncomputable section

namespace ConvexLean.EmptyQuadIncidence

open Projection (EmptyTriangle GeneralPosition RightVertex terrainPoint Visible triangle
  mem_interior_triangle_iff orient_anchor_pos_iff)
open scoped Classical

variable {n : Nat} {P : Input n} {a b c : Fin n}

private abbrev x (P : Input n) (a : Fin n) := (P.pt a).1

private abbrev turn (P : Input n) (a b c : Fin n) := orient (P.pt a) (P.pt b) (P.pt c)

def reflectX (P : Input n) : Input n where
  pt a := (-(P.pt a).1, (P.pt a).2)
  distinct := by
    intro a b he
    have h := congrArg (fun q : Point => (-q.1, q.2)) he
    apply P.distinct
    simpa only [neg_neg] using h

@[simp] theorem reflectX_turn (P : Input n) (a b c : Fin n) :
    turn (reflectX P) a b c = -turn P a b c := by
  unfold turn reflectX orient
  simp only
  ring

theorem reflectX_generalPosition (P : Input n) (hGP : GeneralPosition P) :
    GeneralPosition (reflectX P) := by
  intro a b c hab hac hbc
  simpa [reflectX_turn] using hGP a b c hab hac hbc

private theorem reflected_swapped_turn (P : Input n) (a b c : Fin n) :
    turn (reflectX P) b a c = turn P a b c := by
  rw [reflectX_turn, turn, orient_swap (P.pt b) (P.pt a), neg_neg]

private theorem triangle_swap_first (a b c : Point) : triangle a b c = triangle b a c := by
  unfold triangle
  congr 1
  ext z
  simp [or_left_comm]

private theorem triangle_swap_last (a b c : Point) : triangle a b c = triangle a c b := by
  unfold triangle
  congr 1
  ext z
  simp [or_comm]

private theorem reflected_empty_pos (h : 0 < turn P a b c) :
    EmptyTriangle (reflectX P) b a c ↔ EmptyTriangle P a b c := by
  have hPos : 0 < turn (reflectX P) b a c := by rwa [reflected_swapped_turn]
  unfold EmptyTriangle
  apply forall_congr'
  intro z
  rw [mem_interior_triangle_iff hPos, mem_interior_triangle_iff h]
  change (¬ (0 < turn (reflectX P) b a z ∧ 0 < turn (reflectX P) a c z ∧
    0 < turn (reflectX P) c b z)) ↔
    ¬ (0 < turn P a b z ∧ 0 < turn P b c z ∧ 0 < turn P c a z)
  rw [reflected_swapped_turn, reflected_swapped_turn, reflected_swapped_turn]
  tauto

theorem reflected_swapped_partner (pos : Bool) :
    Partner (reflectX P) pos b a c ↔ Partner P pos a b c := by
  cases pos
  · change (turn (reflectX P) b a c < 0 ∧ _) ↔ (turn P a b c < 0 ∧ _)
    rw [reflected_swapped_turn]
    apply and_congr_right
    intro h
    have hPos : 0 < turn P b a c := by
      rw [turn, orient_swap]
      exact neg_pos.mpr h
    have he := reflected_empty_pos hPos
    unfold EmptyTriangle at he ⊢
    simpa only [triangle_swap_first ((reflectX P).pt a) ((reflectX P).pt b),
      triangle_swap_first (P.pt b) (P.pt a)] using he
  · change (0 < turn (reflectX P) b a c ∧ _) ↔ (0 < turn P a b c ∧ _)
    rw [reflected_swapped_turn]
    exact and_congr_right reflected_empty_pos

theorem right_partner_positive (hGP : GeneralPosition P) (hb : x P a < x P b) (hc : x P a < x P c) :
    Partner P true a b c ↔ Visible P a ⟨b, hb⟩ ⟨c, hc⟩ := by
  constructor
  · intro h
    exact (Projection.visible_iff_emptyTriangle hGP (a := ⟨b, hb⟩) (b := ⟨c, hc⟩)
      ((orient_anchor_pos_iff hb hc).mp h.1)).mpr h.2
  · intro h
    exact ⟨(orient_anchor_pos_iff hb hc).mpr h.1, (Projection.visible_iff_emptyTriangle hGP h.1).mp h⟩

theorem right_partner_negative (hGP : GeneralPosition P) (hb : x P a < x P b) (hc : x P a < x P c) :
    Partner P false a b c ↔ Visible P a ⟨c, hc⟩ ⟨b, hb⟩ := by
  have he : EmptyTriangle P a c b ↔ EmptyTriangle P a b c := by
    unfold EmptyTriangle
    simp only [triangle_swap_last (P.pt a) (P.pt c) (P.pt b)]
  rw [← right_partner_positive hGP hc hb]
  have ht : 0 < turn P a c b ↔ turn P a b c < 0 := by
    change 0 < orient (P.pt a) (P.pt c) (P.pt b) ↔ _
    rw [orient_swap_last, neg_pos]
  change (turn P a b c < 0 ∧ _) ↔ (0 < turn P a c b ∧ _)
  rw [ht, he]

theorem leftHeight_lt_iff (hb : x P a < x P b) (hc : x P c < x P b) :
    (terrainPoint (reflectX P) b (⟨c, neg_lt_neg hc⟩ : RightVertex (reflectX P) b)).2 <
      (terrainPoint (reflectX P) b (⟨a, neg_lt_neg hb⟩ : RightVertex (reflectX P) b)).2 ↔
      x P c < x P a := by
  change 1 / (-x P c - -x P b) < 1 / (-x P a - -x P b) ↔ _
  rw [div_lt_div_iff₀ (sub_pos.mpr (neg_lt_neg hc)) (sub_pos.mpr (neg_lt_neg hb))]
  simp only [one_mul]
  constructor <;> intro h <;> linarith only [h]

theorem left_partner_positive (hGP : GeneralPosition P) (hb : x P a < x P b) (hc : x P c < x P b) :
    (x P c < x P a ∧ Partner P true a b c) ↔
      Visible (reflectX P) b ⟨a, neg_lt_neg hb⟩ ⟨c, neg_lt_neg hc⟩ ∧
      (terrainPoint (reflectX P) b ⟨c, neg_lt_neg hc⟩).2 <
        (terrainPoint (reflectX P) b ⟨a, neg_lt_neg hb⟩).2 := by
  rw [leftHeight_lt_iff hb hc, ← reflected_swapped_partner true,
    right_partner_positive (reflectX_generalPosition P hGP) (neg_lt_neg hb) (neg_lt_neg hc), and_comm]

theorem left_partner_negative (hGP : GeneralPosition P) (hb : x P a < x P b) (hc : x P c < x P b) :
    (x P c < x P a ∧ Partner P false a b c) ↔
      Visible (reflectX P) b ⟨c, neg_lt_neg hc⟩ ⟨a, neg_lt_neg hb⟩ ∧
      (terrainPoint (reflectX P) b ⟨c, neg_lt_neg hc⟩).2 <
        (terrainPoint (reflectX P) b ⟨a, neg_lt_neg hb⟩).2 := by
  rw [leftHeight_lt_iff hb hc, ← reflected_swapped_partner false,
    right_partner_negative (reflectX_generalPosition P hGP) (neg_lt_neg hb) (neg_lt_neg hc), and_comm]

theorem left_height_injective (P : Input n) (hx : Function.Injective (fun i => (P.pt i).1))
    (p : Fin n) : Function.Injective (fun z : RightVertex (reflectX P) p =>
      (terrainPoint (reflectX P) p z).2) := by
  intro u v he
  apply Subtype.ext
  apply hx
  have hu : x P u.val < x P p := neg_lt_neg_iff.mp u.property
  have hv : x P v.val < x P p := neg_lt_neg_iff.mp v.property
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact ((leftHeight_lt_iff hv hu).mpr hlt).ne he
  · exact ((leftHeight_lt_iff hu hv).mpr hgt).ne he.symm

open Projection (projectedTerrain projectedTerrain_visible_iff terrainOrder)

def beforeNextHigher {Q : Input n} {p : Fin n} (hGP : GeneralPosition Q)
    (u v : RightVertex Q p) : Prop :=
  @LT.lt _ (@WithTop.instPreorder _ (terrainOrder Q p hGP).toPreorder).toLT
    (v : WithTop (RightVertex Q p)) (@RaySearch.Terrain.firstHigher _ (terrainOrder Q p hGP)
      inferInstance (projectedTerrain Q p hGP) u)

def afterPrevHigher {Q : Input n} {p : Fin n} (hGP : GeneralPosition Q)
    (u v : RightVertex Q p) : Prop :=
  let reverseOrder := @OrderDual.instLinearOrder (RightVertex Q p) (terrainOrder Q p hGP)
  @LT.lt _ (@WithTop.instPreorder _ reverseOrder.toPreorder).toLT
    ((OrderDual.toDual v : OrderDual (RightVertex Q p)) : WithTop (OrderDual (RightVertex Q p)))
    (@RaySearch.Terrain.firstHigher _ reverseOrder inferInstance
      (@RaySearch.Terrain.reverse _ (terrainOrder Q p hGP) (projectedTerrain Q p hGP))
      (OrderDual.toDual u))

theorem beforeNextHigher_iff_lower {Q : Input n} {p : Fin n} (hGP : GeneralPosition Q)
    (hy : Function.Injective (fun z : RightVertex Q p => (terrainPoint Q p z).2))
    {u v : RightVertex Q p} (hVis : Visible Q p u v) :
    beforeNextHigher hGP u v ↔ (terrainPoint Q p v).2 < (terrainPoint Q p u).2 := by
  simpa only [beforeNextHigher, projectedTerrain] using
    (@RaySearch.Terrain.lower_visible_iff_before_higher _ (terrainOrder Q p hGP) inferInstance
      (projectedTerrain Q p hGP) hy u v ((projectedTerrain_visible_iff Q p hGP u v).mpr hVis)).symm

theorem afterPrevHigher_iff_lower {Q : Input n} {p : Fin n} (hGP : GeneralPosition Q)
    (hy : Function.Injective (fun z : RightVertex Q p => (terrainPoint Q p z).2))
    {u v : RightVertex Q p} (hVis : Visible Q p v u) :
    afterPrevHigher hGP u v ↔ (terrainPoint Q p v).2 < (terrainPoint Q p u).2 := by
  let order := terrainOrder Q p hGP
  let reverseOrder := @OrderDual.instLinearOrder (RightVertex Q p) order
  let terrain := projectedTerrain Q p hGP
  let reversed := @RaySearch.Terrain.reverse _ order terrain
  have hReverse := (@RaySearch.Terrain.reverse_visible_iff _ order terrain v u).mpr
    ((projectedTerrain_visible_iff Q p hGP v u).mpr hVis)
  have hYrev : Function.Injective (fun z : OrderDual (RightVertex Q p) => (reversed.pt z).2) := by
    intro i j hij
    exact congrArg OrderDual.toDual (hy hij)
  exact (@RaySearch.Terrain.lower_visible_iff_before_higher _ reverseOrder inferInstance
    reversed hYrev (OrderDual.toDual u) (OrderDual.toDual v) hReverse).symm

def fullNeighbors (P : Input n) {a : Fin n} (u : RightVertex P a) (pos : Bool) :
    Finset (RightVertex P a) := Finset.univ.filter fun v =>
  if pos then Visible P a u v else Visible P a v u

def boundedNeighbors (P : Input n) {b : Fin n} (hGP : GeneralPosition P)
    (u : RightVertex (reflectX P) b) (pos : Bool) : Finset (RightVertex (reflectX P) b) :=
  let hGP' := reflectX_generalPosition P hGP
  Finset.univ.filter fun v =>
    if pos then Visible (reflectX P) b u v ∧ beforeNextHigher hGP' u v
    else Visible (reflectX P) b v u ∧ afterPrevHigher hGP' u v

theorem mem_fullNeighbors_iff (hGP : GeneralPosition P) (hab : x P a < x P b)
    (pos : Bool) (v : RightVertex P a) :
    v ∈ fullNeighbors P ⟨b, hab⟩ pos ↔ Partner P pos a b v.val := by
  cases pos
  · simp [fullNeighbors, right_partner_negative hGP hab v.property]
  · simp [fullNeighbors, right_partner_positive hGP hab v.property]

theorem mem_boundedNeighbors_iff (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hab : x P a < x P b) (pos : Bool)
    (v : RightVertex (reflectX P) b) :
    v ∈ boundedNeighbors P hGP ⟨a, neg_lt_neg hab⟩ pos ↔
      x P v.val < x P a ∧ Partner P pos a b v.val := by
  have hGP' := reflectX_generalPosition P hGP
  have hInj := left_height_injective P hx b
  have hv : x P v.val < x P b := neg_lt_neg_iff.mp v.property
  cases pos
  · simp only [boundedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ite_false]
    rw [left_partner_negative hGP hab hv]
    exact and_congr_right fun hVis => afterPrevHigher_iff_lower hGP' hInj hVis
  · simp only [boundedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, ite_true]
    rw [left_partner_positive hGP hab hv]
    exact and_congr_right fun hVis => beforeNextHigher_iff_lower hGP' hInj hVis

theorem count_partners_two_anchors (hGP : GeneralPosition P)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hab : x P a < x P b) (pos : Bool) :
    (partners P pos a b).card = (fullNeighbors P ⟨b, hab⟩ pos).card +
      (boundedNeighbors P hGP ⟨a, neg_lt_neg hab⟩ pos).card := by
  let first := fullNeighbors P ⟨b, hab⟩ pos
  let second := boundedNeighbors P hGP ⟨a, neg_lt_neg hab⟩ pos
  have hNo : Disjoint (first.image Subtype.val) (second.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro j hFirst hSecond
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hFirst
    obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hSecond
    obtain ⟨hvBefore, _⟩ := (mem_boundedNeighbors_iff hGP hx hab pos v).mp hv
    exact u.property.not_gt (hvEq ▸ hvBefore)
  have hSet : partners P pos a b = first.image Subtype.val ∪ second.image Subtype.val := by
    ext j
    simp only [mem_partners, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      have hne : j ≠ a := by
        intro he
        subst j
        cases pos
        · have ht : turn P a b a < 0 := h.1
          simp [turn, orient] at ht
        · have ht : 0 < turn P a b a := h.1
          simp [turn, orient] at ht
      rcases lt_or_gt_of_ne (fun he => hne (hx he)) with hj | hj
      · exact Or.inr ⟨⟨j, neg_lt_neg (hj.trans hab)⟩,
          (mem_boundedNeighbors_iff hGP hx hab pos _).mpr ⟨hj, h⟩, rfl⟩
      · exact Or.inl ⟨⟨j, hj⟩, (mem_fullNeighbors_iff hGP hab pos _).mpr h, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact (mem_fullNeighbors_iff hGP hab pos u).mp hu
      · exact ((mem_boundedNeighbors_iff hGP hx hab pos v).mp hv).2
  rw [hSet, Finset.card_union_of_disjoint hNo,
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective]

end ConvexLean.EmptyQuadIncidence
