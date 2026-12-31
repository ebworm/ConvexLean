import ConvexLean.Geometry
import ConvexLean.Scan
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Order.Prod.Lex.Basic

/-! A single direction schedule for all starting vertices. The groups are in
    counterclockwise order from the downward vertical. Their members are
    stored in reverse execution order, as required by Scan.inPlace. -/
noncomputable section
namespace ConvexLean.Directions

open Scan (Edge)
open Prod.Lex

variable {n : ℕ}

def edgesFrom (u : Fin n) : List (Edge (Fin n)) :=
  ((List.finRange n).erase u).map ((u, ·))

def allEdges (n : ℕ) : List (Edge (Fin n)) :=
  (List.finRange n).flatMap edgesFrom

@[simp] theorem mem_edgesFrom {u : Fin n} {e : Edge (Fin n)} :
    e ∈ edgesFrom u ↔ e.1 = u ∧ e.2 ≠ u := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    refine ⟨rfl, ?_⟩
    change v ≠ u
    rintro rfl
    exact (List.nodup_finRange n).not_mem_erase hv
  · rintro ⟨hu, hn⟩
    exact List.mem_map.mpr ⟨e.2, (List.mem_erase_of_ne hn).mpr (List.mem_finRange _),
      Prod.ext hu.symm rfl⟩

@[simp] theorem mem_allEdges {e : Edge (Fin n)} :
    e ∈ allEdges n ↔ e.1 ≠ e.2 := by
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h
    obtain ⟨hs, ht⟩ := mem_edgesFrom.mp hu
    exact fun he => ht (he.symm.trans hs)
  · intro h
    exact List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _, mem_edgesFrom.mpr ⟨rfl, h.symm⟩⟩

theorem nodup_allEdges (n : ℕ) : (allEdges n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun u _ => ((List.nodup_finRange n).erase u).map ?_, ?_⟩
  · intro a b h
    exact congrArg Prod.snd h
  · apply (List.nodup_finRange n).imp
    intro u v huv
    change List.Disjoint (edgesFrom u) (edgesFrom v)
    intro e hu hv
    exact huv ((mem_edgesFrom.mp hu).1.symm.trans (mem_edgesFrom.mp hv).1)

@[simp] theorem length_edgesFrom (u : Fin n) : (edgesFrom u).length = n - 1 := by
  simp [edgesFrom, List.length_erase_of_mem (List.mem_finRange u)]

@[simp] theorem length_allEdges (n : ℕ) : (allEdges n).length = n * (n - 1) := by
  simp [allEdges, List.length_flatMap]

/-- The rightward half-turn precedes the leftward half-turn. -/
def half (P : Input n) (e : Edge (Fin n)) : ℕ :=
  if (P.pt e.1).1 < (P.pt e.2).1 then 0 else 1

def direction (P : Input n) (e : Edge (Fin n)) : ℕ ×ₗ ℝ :=
  toLex (half P e, slope (P.pt e.1) (P.pt e.2))

def directionLT (P : Input n) (a b : Edge (Fin n)) : Prop :=
  direction P a < direction P b

theorem half_eq_zero {P : Input n} {e : Edge (Fin n)} :
    half P e = 0 ↔ (P.pt e.1).1 < (P.pt e.2).1 := by
  simp [half]

theorem half_eq_one {P : Input n} {e : Edge (Fin n)} :
    half P e = 1 ↔ ¬ (P.pt e.1).1 < (P.pt e.2).1 := by
  simp [half]

theorem directionLT_iff {P : Input n} {a b : Edge (Fin n)} :
    directionLT P a b ↔ half P a < half P b ∨ half P a = half P b ∧
      slope (P.pt a.1) (P.pt a.2) < slope (P.pt b.1) (P.pt b.2) :=
  Prod.Lex.toLex_lt_toLex

theorem same_direction_iff {P : Input n} {a b : Edge (Fin n)} :
    direction P a = direction P b ↔ half P a = half P b ∧
      slope (P.pt a.1) (P.pt a.2) = slope (P.pt b.1) (P.pt b.2) := by
  change toLex (_, _) = toLex (_, _) ↔ _
  rw [toLex_inj, Prod.mk.injEq]

/-- Tie-breaking by source coordinate prevents same-group feeding. -/
def sourceOrder (P : Input n) (e : Edge (Fin n)) : ℝ :=
  if half P e = 0 then (P.pt e.1).1 else -(P.pt e.1).1

def edgeKey (P : Input n) (e : Edge (Fin n)) : (ℕ ×ₗ ℝ) ×ₗ ℝ :=
  toLex (direction P e, sourceOrder P e)

def edgeLE (P : Input n) (a b : Edge (Fin n)) : Prop := edgeKey P a ≤ edgeKey P b

def dx (P : Input n) (e : Edge (Fin n)) : ℝ := (P.pt e.2).1 - (P.pt e.1).1

def dy (P : Input n) (e : Edge (Fin n)) : ℝ := (P.pt e.2).2 - (P.pt e.1).2

/-- A positive denominator for slope comparison. The zero case extends the
    comparator to inputs which have not yet been sheared. -/
def slopeDenom (P : Input n) (e : Edge (Fin n)) : ℝ :=
  if dx P e = 0 then 1 else |dx P e|

def slopeNum (P : Input n) (e : Edge (Fin n)) : ℝ :=
  if dx P e = 0 then 0 else if dx P e < 0 then -dy P e else dy P e

theorem slopeDenom_pos (P : Input n) (e : Edge (Fin n)) : 0 < slopeDenom P e := by
  by_cases h : dx P e = 0
  · simp [slopeDenom, h]
  · simp [slopeDenom, h]

theorem slope_fraction (P : Input n) (e : Edge (Fin n)) :
    slope (P.pt e.1) (P.pt e.2) = slopeNum P e / slopeDenom P e := by
  change dy P e / dx P e = slopeNum P e / slopeDenom P e
  by_cases h : dx P e = 0
  · simp [slopeNum, slopeDenom, h]
  · rcases lt_or_gt_of_ne h with hn | hp
    · simp [slopeNum, slopeDenom, h, hn, abs_of_neg hn, neg_div_neg_eq]
    · simp [slopeNum, slopeDenom, h, hp.not_gt, abs_of_pos hp]

def crossTerm (P : Input n) (a b : Edge (Fin n)) : ℝ := slopeNum P a * slopeDenom P b

theorem slope_lt_iff_cross (P : Input n) (a b : Edge (Fin n)) :
    slope (P.pt a.1) (P.pt a.2) < slope (P.pt b.1) (P.pt b.2) ↔
      crossTerm P a b < crossTerm P b a := by
  rw [slope_fraction P a, slope_fraction P b]
  exact div_lt_div_iff₀ (slopeDenom_pos P a) (slopeDenom_pos P b)

theorem slope_eq_iff_cross (P : Input n) (a b : Edge (Fin n)) :
    slope (P.pt a.1) (P.pt a.2) = slope (P.pt b.1) (P.pt b.2) ↔
      crossTerm P a b = crossTerm P b a := by
  rw [slope_fraction P a, slope_fraction P b]
  exact div_eq_div_iff (slopeDenom_pos P a).ne' (slopeDenom_pos P b).ne'

def edgeLEBool (P : Input n) (a b : Edge (Fin n)) : Bool :=
  decide (half P a < half P b ∨ half P a = half P b ∧
    (crossTerm P a b < crossTerm P b a ∨
      crossTerm P a b = crossTerm P b a ∧ sourceOrder P a ≤ sourceOrder P b))

@[simp] theorem edgeLEBool_eq_true {P : Input n} {a b : Edge (Fin n)} :
    edgeLEBool P a b = true ↔ edgeLE P a b := by
  simp only [edgeLEBool, decide_eq_true_eq, edgeLE, edgeKey, Prod.Lex.toLex_le_toLex,
    Prod.Lex.toLex_lt_toLex,
    ← slope_lt_iff_cross P a b, ← slope_eq_iff_cross P a b, direction, toLex_inj,
    Prod.mk.injEq]
  tauto

theorem edgeLE_refl (P : Input n) (a : Edge (Fin n)) : edgeLE P a a := le_rfl

theorem edgeLE_trans (P : Input n) (a b c : Edge (Fin n)) :
    edgeLE P a b → edgeLE P b c → edgeLE P a c := le_trans

theorem edgeLE_total (P : Input n) (a b : Edge (Fin n)) :
    edgeLE P a b ∨ edgeLE P b a := le_total _ _

theorem sorted_directions {P : Input n} {es : List (Edge (Fin n))}
    (h : es.Pairwise (edgeLE P)) : es.Pairwise (fun a b => direction P a ≤ direction P b) :=
  h.imp (fun h => (Prod.Lex.toLex_le_toLex'.mp h).1)

theorem sorted_same_direction_no_feed {P : Input n}
    (hx : Function.Injective (fun i => (P.pt i).1)) {a b : Edge (Fin n)}
    (hb : b.1 ≠ b.2) (h : edgeLE P a b) (hd : direction P a = direction P b) :
    a.1 ≠ b.2 := by
  have hSource := (Prod.Lex.toLex_le_toLex'.mp h).2 hd
  have hh := (same_direction_iff.mp hd).1
  by_cases hRight : half P b = 0
  · have hr : (P.pt b.1).1 < (P.pt b.2).1 := half_eq_zero.mp hRight
    have hax : (P.pt a.1).1 ≤ (P.pt b.1).1 := by
      simpa [sourceOrder, hh, hRight] using hSource
    intro he
    exact (hr.not_ge) (he ▸ hax)
  · have hnr : ¬ (P.pt b.1).1 < (P.pt b.2).1 := fun h => hRight (half_eq_zero.mpr h)
    have hl : (P.pt b.2).1 < (P.pt b.1).1 :=
      lt_of_le_of_ne (le_of_not_gt hnr) (fun h => hb (hx h.symm))
    have hax : (P.pt b.1).1 ≤ (P.pt a.1).1 := by
      simpa [sourceOrder, hh, hRight] using hSource
    intro he
    exact (hl.not_ge) (he ▸ hax)

def sortedEdges (P : Input n) : List (Edge (Fin n)) :=
  (allEdges n).mergeSort (edgeLEBool P)

theorem sortedEdges_perm (P : Input n) : (sortedEdges P).Perm (allEdges n) :=
  List.mergeSort_perm _ _

theorem sortedEdges_sorted (P : Input n) : (sortedEdges P).Pairwise (edgeLE P) := by
  apply List.Pairwise.imp (fun h => edgeLEBool_eq_true.mp h)
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    exact edgeLEBool_eq_true.mpr
      (edgeLE_trans P a b c (edgeLEBool_eq_true.mp hab) (edgeLEBool_eq_true.mp hbc))
  · intro a b
    rw [Bool.or_eq_true]
    exact (edgeLE_total P a b).imp edgeLEBool_eq_true.mpr edgeLEBool_eq_true.mpr

section Grouping

variable {A K : Type} [LinearOrder K]

def pushGroup (key : A → K) (a : A) : List (List A) → List (List A)
  | (b :: rest) :: bs =>
      if key a = key b then (a :: b :: rest) :: bs else [a] :: (b :: rest) :: bs
  | bs => [a] :: bs

/-- Make the maximal equal-key runs of a sorted list in one pass. -/
def groupByKey (key : A → K) : List A → List (List A)
  | [] => []
  | a :: as => pushGroup key a (groupByKey key as)

theorem flatten_pushGroup (key : A → K) (a : A) (bs : List (List A)) :
    (pushGroup key a bs).flatten = a :: bs.flatten := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases b with
    | nil => rfl
    | cons x xs => simp only [pushGroup]; split <;> rfl

@[simp] theorem flatten_groupByKey (key : A → K) (as : List A) :
    (groupByKey key as).flatten = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [groupByKey, flatten_pushGroup, ih]

structure Grouped (key : A → K) (bs : List (List A)) : Prop where
  nonempty : [] ∉ bs
  homogeneous : ∀ b ∈ bs, ∀ a ∈ b, ∀ c ∈ b, key a = key c
  ordered : bs.Pairwise (fun b c => ∀ a ∈ b, ∀ d ∈ c, key a < key d)

theorem groupByKey_grouped (key : A → K) (as : List A)
    (h : as.Pairwise (fun a b => key a ≤ key b)) : Grouped key (groupByKey key as) := by
  induction as with
  | nil => exact ⟨by simp [groupByKey], by simp [groupByKey], List.Pairwise.nil⟩
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    have hi := ih hs
    rw [groupByKey]
    cases hg : groupByKey key as with
    | nil =>
      exact ⟨by simp [pushGroup],
        by simp [pushGroup], by simp [pushGroup]⟩
    | cons b bs =>
      have hi : Grouped key (b :: bs) := by simpa only [hg] using hi
      have hHead : ∀ x ∈ b, key a ≤ key x := fun x hx =>
        ha x (by rw [← flatten_groupByKey key as, hg]; simp [hx])
      cases b with
      | nil => exact False.elim (hi.nonempty (List.mem_cons_self ..))
      | cons b rest =>
        have hHom := hi.homogeneous (b :: rest) (List.mem_cons_self ..)
        have ⟨hCross, hTail⟩ := List.pairwise_cons.mp hi.ordered
        by_cases he : key a = key b
        · simp only [pushGroup, ite_eq_left he]
          refine ⟨by simpa using hi.nonempty, ?_, List.pairwise_cons.mpr ⟨?_, hTail⟩⟩
          · intro c hc x hx y hy
            rcases List.mem_cons.mp hc with rfl | hc
            · have hax : key a = key x := by
                rcases List.mem_cons.mp hx with rfl | hx
                · rfl
                · exact he.trans (hHom b (List.mem_cons_self ..) x hx)
              have hay : key a = key y := by
                rcases List.mem_cons.mp hy with rfl | hy
                · rfl
                · exact he.trans (hHom b (List.mem_cons_self ..) y hy)
              exact hax.symm.trans hay
            · exact hi.homogeneous c (List.mem_cons_of_mem _ hc) x hx y hy
          · intro c hc x hx y hy
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [he]
              exact hCross c hc b (List.mem_cons_self ..) y hy
            · exact hCross c hc x hx y hy
        · simp only [pushGroup, ite_eq_right he]
          refine ⟨by simpa using hi.nonempty, ?_, List.pairwise_cons.mpr ⟨?_, hi.ordered⟩⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · simp
            · exact hi.homogeneous c hc
          · intro c hc x hx y hy
            have hlt := lt_of_le_of_ne (hHead b (List.mem_cons_self ..)) he
            rw [List.mem_singleton.mp hx]
            rcases List.mem_cons.mp hc with rfl | hc
            · rw [← hHom b (List.mem_cons_self ..) y hy]
              exact hlt
            · exact hlt.trans (hCross c hc b (List.mem_cons_self ..) y hy)

end Grouping

def groupsOf (P : Input n) (es : List (Edge (Fin n))) : List (List (Edge (Fin n))) :=
  groupByKey (direction P) es

def schedule (P : Input n) : List (List (Edge (Fin n))) := groupsOf P (sortedEdges P)

theorem groupsOf_safe {P : Input n} (hx : Function.Injective (fun i => (P.pt i).1))
    {es : List (Edge (Fin n))} (hp : es.Perm (allEdges n)) (hs : es.Pairwise (edgeLE P)) :
    ∀ b ∈ groupsOf P es, Scan.Safe b := by
  have hg := groupByKey_grouped (direction P) es (sorted_directions hs)
  intro b hb
  have hsub : List.Sublist b es := by
    rw [← flatten_groupByKey (direction P) es]
    exact List.sublist_flatten_of_mem hb
  unfold Scan.Safe
  apply List.Pairwise.imp_of_mem ?_ (hs.sublist hsub)
  intro a c ha hc hle
  exact sorted_same_direction_no_feed hx (mem_allEdges.mp (hp.mem_iff.mp (hsub.subset hc)))
    hle (hg.homogeneous b hb a ha c hc)

theorem schedule_safe {P : Input n} (hx : Function.Injective (fun i => (P.pt i).1)) :
    ∀ b ∈ schedule P, Scan.Safe b :=
  groupsOf_safe hx (sortedEdges_perm P) (sortedEdges_sorted P)

theorem schedule_grouped (P : Input n) : Grouped (direction P) (schedule P) :=
  groupByKey_grouped _ _ (sorted_directions (sortedEdges_sorted P))

theorem schedule_flatten_perm (P : Input n) : (schedule P).flatten.Perm (allEdges n) := by
  simpa [schedule, groupsOf] using sortedEdges_perm P

theorem schedule_flatten_nodup (P : Input n) : (schedule P).flatten.Nodup :=
  (schedule_flatten_perm P).nodup_iff.mpr (nodup_allEdges n)

@[simp] theorem schedule_flatten_length (P : Input n) :
    (schedule P).flatten.length = n * (n - 1) :=
  (schedule_flatten_perm P).length_eq.trans (length_allEdges n)

section Selection

variable {V K : Type} [LinearOrder K] {key : Scan.Edge V → K}

/-- Restrict a direction schedule to a prefix, preserving all ordering invariants. -/
theorem Grouped.prefix {bs gs : List (List (Scan.Edge V))}
    (h : Grouped key (bs ++ gs)) : Grouped key bs := by
  refine ⟨fun he => h.nonempty (List.mem_append.mpr (Or.inl he)), ?_, ?_⟩
  · exact fun b hb => h.homogeneous b (List.mem_append.mpr (Or.inl hb))
  · exact (List.pairwise_append.mp h.ordered).1

theorem selected_iff_ordered {bs : List (List (Scan.Edge V))} {es : List (Scan.Edge V)}
    (h : Grouped key bs) :
    Scan.Selected bs es ↔ es.Pairwise (fun e f => key e < key f) ∧ es ⊆ bs.flatten := by
  induction bs using List.reverseRecOn generalizing es with
  | nil =>
    constructor
    · intro hSel
      obtain rfl := Scan.Selected.nil_iff.mp hSel
      exact ⟨List.Pairwise.nil, List.nil_subset _⟩
    · intro hSel
      exact Scan.Selected.nil_iff.mpr (List.subset_nil.mp hSel.2)
  | append_singleton bs b ih =>
    have hp : Grouped key bs := h.prefix
    have hCross := (List.pairwise_append.mp h.ordered).2.2
    have hBetween : ∀ a ∈ bs.flatten, ∀ c ∈ b, key a < key c := by
      intro a ha c hc
      obtain ⟨g, hg, hga⟩ := List.mem_flatten.mp ha
      exact hCross g hg b (List.mem_singleton_self b) a hga c hc
    have hSame := h.homogeneous b (List.mem_append.mpr (Or.inr (by simp)))
    have hFlatten : (bs ++ [b]).flatten = bs.flatten ++ b := by simp
    constructor
    · intro hSel
      rcases Scan.Selected.snoc_iff.mp hSel with hOld | ⟨e, he, old, rfl, hOld⟩
      · obtain ⟨hOrd, hMem⟩ := (ih hp).mp hOld
        refine ⟨hOrd, ?_⟩
        intro a ha
        rw [hFlatten]
        exact List.mem_append.mpr (Or.inl (hMem ha))
      · obtain ⟨hOrd, hMem⟩ := (ih hp).mp hOld
        refine ⟨List.pairwise_append.mpr ⟨hOrd, by simp, ?_⟩, ?_⟩
        · intro a ha c hc
          obtain rfl := List.mem_singleton.mp hc
          exact hBetween a (hMem ha) c he
        · intro a ha
          rw [hFlatten]
          rcases List.mem_append.mp ha with ha | ha
          · exact List.mem_append.mpr (Or.inl (hMem ha))
          · obtain rfl := List.mem_singleton.mp ha
            exact List.mem_append.mpr (Or.inr he)
    · rintro ⟨hOrd, hMem⟩
      cases es using List.reverseRecOn with
      | nil =>
        exact Scan.Selected.skip ((ih hp).mpr ⟨List.Pairwise.nil, List.nil_subset _⟩)
      | append_singleton old e =>
        obtain ⟨hOld, _, hLast⟩ := List.pairwise_append.mp hOrd
        have hMem' : old ++ [e] ⊆ bs.flatten ++ b := hFlatten ▸ hMem
        by_cases he : e ∈ b
        · apply Scan.Selected.take he
          apply (ih hp).mpr
          refine ⟨hOld, ?_⟩
          intro a ha
          rcases List.mem_append.mp (hMem' (List.mem_append.mpr (Or.inl ha))) with ha' | ha'
          · exact ha'
          · exact False.elim ((hLast a ha e (List.mem_singleton_self e)).ne (hSame a ha' e he))
        · apply Scan.Selected.skip
          apply (ih hp).mpr
          refine ⟨hOrd, ?_⟩
          have heOld : e ∈ bs.flatten :=
            (List.mem_append.mp (hMem' (List.mem_append.mpr (Or.inr (by simp))))).resolve_right he
          intro a ha
          rcases List.mem_append.mp (hMem' ha) with ha' | ha'
          · exact ha'
          · rcases List.mem_append.mp ha with haOld | haLast
            · exact False.elim ((hLast a haOld e (List.mem_singleton_self e)).not_gt
                (hBetween e heOld a ha'))
            · exact False.elim (he (List.mem_singleton.mp haLast ▸ ha'))

end Selection

theorem groupsOf_selected_iff {P : Input n} {sorted es : List (Edge (Fin n))}
    (hp : sorted.Perm (allEdges n)) (hs : sorted.Pairwise (edgeLE P)) :
    Scan.Selected (groupsOf P sorted) es ↔
      es.Pairwise (directionLT P) ∧ ∀ e ∈ es, e.1 ≠ e.2 := by
  unfold groupsOf
  rw [selected_iff_ordered (groupByKey_grouped _ _ (sorted_directions hs))]
  rw [flatten_groupByKey]
  exact and_congr_right fun _ => ⟨fun h e he => mem_allEdges.mp (hp.mem_iff.mp (h he)),
    fun h e he => hp.mem_iff.mpr (mem_allEdges.mpr (h e he))⟩

theorem schedule_selected_iff {P : Input n} {es : List (Edge (Fin n))} :
    Scan.Selected (schedule P) es ↔ es.Pairwise (directionLT P) ∧ ∀ e ∈ es, e.1 ≠ e.2 :=
  groupsOf_selected_iff (sortedEdges_perm P) (sortedEdges_sorted P)

theorem schedule_walk_iff {P : Input n} {p v : Fin n} {es : List (Edge (Fin n))} :
    Scan.Walk p (schedule P) v es ↔
      (es.Pairwise (directionLT P) ∧ ∀ e ∈ es, e.1 ≠ e.2) ∧ Scan.Path p v es :=
  and_congr_left fun _ => schedule_selected_iff

end ConvexLean.Directions

