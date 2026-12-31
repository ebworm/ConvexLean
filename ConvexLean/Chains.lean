import ConvexLean.Boundary
import Mathlib.Data.Finset.Sort

noncomputable section
namespace ConvexLean

open scoped List

variable {n : ℕ} {P : Input n}

def XSorted (P : Input n) (vs : List (Fin n)) : Prop :=
  vs.Pairwise fun a b => (P.pt a).1 < (P.pt b).1

def CW (P : Input n) (vs : List (Fin n)) : Prop :=
  ∀ a b c, [a, b, c] <+ vs → orient (P.pt a) (P.pt b) (P.pt c) < 0

structure StrictChains (P : Input n) (p q : Fin n) (lower upper : List (Fin n)) : Prop where
  lowerSorted : XSorted P (p :: lower ++ [q])
  upperSorted : XSorted P (p :: upper ++ [q])
  lowerTurns : CCW P (p :: lower ++ [q])
  upperTurns : CW P (p :: upper ++ [q])

theorem XSorted.nodup {vs : List (Fin n)} (h : XSorted P vs) : vs.Nodup :=
  h.imp fun ha he => (ne_of_lt ha) (congrArg (fun i => (P.pt i).1) he)

theorem XSorted.lt_of_pair {a b : Fin n} {vs : List (Fin n)}
    (h : XSorted P vs) (hab : [a, b] <+ vs) : (P.pt a).1 < (P.pt b).1 :=
  List.pairwise_cons.mp (h.sublist hab) |>.1 b (by simp)

theorem XSorted.lt_of_triple {a b c : Fin n} {vs : List (Fin n)}
    (h : XSorted P vs) (habc : [a, b, c] <+ vs) :
    (P.pt a).1 < (P.pt b).1 ∧ (P.pt b).1 < (P.pt c).1 := by
  have ht := List.pairwise_cons.mp (h.sublist habc)
  exact ⟨ht.1 b (by simp), (List.pairwise_cons.mp ht.2).1 c (by simp)⟩

theorem XSorted.bounds {p q : Fin n} {xs : List (Fin n)}
    (h : XSorted P (p :: xs ++ [q])) {z : Fin n} (hz : z ∈ p :: xs ++ [q]) :
    (P.pt p).1 ≤ (P.pt z).1 ∧ (P.pt z).1 ≤ (P.pt q).1 := by
  obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
  obtain ⟨_, _, hq⟩ := List.pairwise_append.mp ht
  constructor
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact (hp z hz).le
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact (hp q (by simp)).le
    · rcases List.mem_append.mp hz with hz | hz
      · exact (hq z hz q (by simp)).le
      · rcases List.mem_singleton.mp hz with rfl
        exact le_rfl

theorem XSorted.endpoints {p q : Fin n} {xs : List (Fin n)}
    (h : XSorted P (p :: xs ++ [q])) : (P.pt p).1 < (P.pt q).1 :=
  (List.pairwise_cons.mp h).1 q (by simp)

theorem XSorted.interior {p q : Fin n} {xs : List (Fin n)}
    (h : XSorted P (p :: xs ++ [q])) {z : Fin n} (hz : z ∈ xs) :
    (P.pt p).1 < (P.pt z).1 ∧ (P.pt z).1 < (P.pt q).1 := by
  obtain ⟨hp, ht⟩ := List.pairwise_cons.mp h
  obtain ⟨_, _, hq⟩ := List.pairwise_append.mp ht
  exact ⟨hp z (List.mem_append_left _ hz), hq z hz q (by simp)⟩

theorem CW.ccw_reverse {vs : List (Fin n)} (h : CW P vs) : CCW P vs.reverse := by
  intro a b c hs
  have ht : [c, b, a] <+ vs := by simpa using hs.reverse
  have ho := h c b a ht
  rw [orient_cycle (P.pt c) (P.pt b) (P.pt a), orient_swap] at ho
  exact neg_lt_zero.mp ho

theorem CCW.cw_reverse {vs : List (Fin n)} (h : CCW P vs) : CW P vs.reverse := by
  intro a b c hs
  have ht : [c, b, a] <+ vs := by simpa using hs.reverse
  have ho := h c b a ht
  rw [orient_cycle (P.pt c) (P.pt b) (P.pt a), orient_swap] at ho
  exact neg_pos.mp ho

private theorem exists_sorted_finset (P : Input n) (s : Finset (Fin n))
    (hx : Function.Injective fun i => (P.pt i).1) :
    ∃ vs : List (Fin n), XSorted P vs ∧ vs.toFinset = s ∧ vs.length = s.card := by
  let r (a b : Fin n) := (P.pt a).1 ≤ (P.pt b).1
  letI : IsTrans (Fin n) r := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => hx (le_antisymm h₁ h₂)⟩
  letI : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  classical
  refine ⟨s.sort r, ?_, s.sort_toFinset r, s.length_sort r⟩
  exact (List.pairwise_and_iff.mpr ⟨s.pairwise_sort r, s.sort_nodup r⟩).imp
    (fun h => h.1.lt_of_ne (fun he => h.2 (hx he)))

/-- A convex-position set with two or more points splits at its horizontal extremes.
    Either interior list may be empty. -/
theorem position_split_chains (P : Input n) (s : Finset (Fin n))
    (hx : Function.Injective fun i => (P.pt i).1) (hs : InConvexPosition (pts P s))
    (hsize : 2 ≤ s.card) :
    ∃ (p q : Fin n) (lower upper : List (Fin n)), StrictChains P p q lower upper ∧
      ((p :: lower ++ [q]) ++ upper.reverse).toFinset = s := by
  obtain ⟨vs, hsort, hset, hlen⟩ := exists_sorted_finset P s hx
  cases vs with
  | nil => simp at hlen; omega
  | cons p rs =>
    cases rs using List.reverseRecOn with
    | nil => simp at hlen; omega
    | append_singleton xs q =>
      let lower := xs.filter fun z => decide ((P.pt z).2 < height (P.pt p) (P.pt q) (P.pt z).1)
      let upper := xs.filter fun z => decide (height (P.pt p) (P.pt q) (P.pt z).1 < (P.pt z).2)
      have hsub (ys : List (Fin n)) (hy : ys <+ xs) :
          p :: ys ++ [q] <+ p :: xs ++ [q] := (hy.append (List.Sublist.refl [q])).cons_cons p
      have hlow := hsub lower List.filter_sublist
      have hupp := hsub upper List.filter_sublist
      have hpoint (z : Fin n) (hz : z ∈ p :: xs ++ [q]) : P.pt z ∈ pts P s := by
        refine ⟨z, ?_, rfl⟩
        rw [← hset]
        exact List.mem_toFinset.mpr hz
      have hp := hpoint p (by simp)
      have hq := hpoint q (by simp)
      have hinterior (ys : List (Fin n)) (hy : ys <+ xs) (a b c : Fin n)
          (habc : [a, b, c] <+ p :: ys ++ [q]) : b ∈ ys := by
        have htri := habc.trans (hsub ys hy)
        have ha := htri.subset (by simp : a ∈ [a, b, c])
        have hc := htri.subset (by simp : c ∈ [a, b, c])
        have hab := hsort.lt_of_triple htri
        have hb := habc.subset (by simp : b ∈ [a, b, c])
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (not_lt_of_ge (hsort.bounds ha).1 hab.1).elim
        rcases List.mem_append.mp hb with hb | hb
        · exact hb
        · have he : b = q := by simpa using hb
          subst b
          exact (not_lt_of_ge (hsort.bounds hc).2 hab.2).elim
      refine ⟨p, q, lower, upper, ⟨hsort.sublist hlow, hsort.sublist hupp, ?_, ?_⟩, ?_⟩
      · intro a b c habc
        have htri := habc.trans hlow
        have hlt := hsort.lt_of_triple htri
        have hb := hinterior lower List.filter_sublist a b c habc
        have hbSide : (P.pt b).2 < height (P.pt p) (P.pt q) (P.pt b).1 := by
          simpa [lower] using (List.mem_filter.mp hb).2
        have hB := hsort.interior (List.filter_sublist.subset hb)
        exact lower_vertex_turn hs (hpoint _ (htri.subset (by simp)))
          (hpoint _ (htri.subset (by simp))) (hpoint _ (htri.subset (by simp))) hp hq
          hlt.1 hlt.2 hB.1 hB.2 hbSide.le
      · intro a b c habc
        have htri := habc.trans hupp
        have hlt := hsort.lt_of_triple htri
        have hb := hinterior upper List.filter_sublist a b c habc
        have hbSide : height (P.pt p) (P.pt q) (P.pt b).1 < (P.pt b).2 := by
          simpa [upper] using (List.mem_filter.mp hb).2
        have hB := hsort.interior (List.filter_sublist.subset hb)
        exact upper_vertex_turn hs (hpoint _ (htri.subset (by simp)))
          (hpoint _ (htri.subset (by simp))) (hpoint _ (htri.subset (by simp))) hp hq
          hlt.1 hlt.2 hB.1 hB.2 hbSide.le
      · rw [← hset]
        ext z
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, or_assoc, List.mem_reverse]
        constructor
        · rintro (rfl | hz | rfl | hz)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (List.filter_sublist.subset hz))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl (List.filter_sublist.subset hz))
        · rintro (rfl | hz | rfl)
          · exact Or.inl rfl
          · have hx := hsort.interior hz
            have hne := vertex_off_chord hs hp (hpoint _ (by simp [hz])) hq hx.1 hx.2
            rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inr (Or.inl (by simp [lower, hz, h]))
            · exact Or.inr (Or.inr (Or.inr (by simp [upper, hz, h])))
          · exact Or.inr (Or.inr (Or.inl rfl))

private theorem endpoint_triple {p q z : Fin n} {xs : List (Fin n)} (hz : z ∈ xs) :
    [p, z, q] <+ p :: xs ++ [q] :=
  ((List.singleton_sublist.mpr hz).append (List.Sublist.refl [q])).cons_cons p

theorem StrictChains.lower_below {p q z : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) (hz : z ∈ lower) :
    (P.pt z).2 < height (P.pt p) (P.pt q) (P.pt z).1 := by
  have ho := h.lowerTurns p z q (endpoint_triple hz)
  rw [orient_swap_last] at ho
  exact (orient_neg_iff_below h.lowerSorted.endpoints).mp (neg_pos.mp ho)

theorem StrictChains.upper_above {p q z : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) (hz : z ∈ upper) :
    height (P.pt p) (P.pt q) (P.pt z).1 < (P.pt z).2 := by
  have ho := h.upperTurns p z q (endpoint_triple hz)
  rw [orient_swap_last] at ho
  exact (orient_pos_iff_above h.upperSorted.endpoints).mp (neg_lt_zero.mp ho)

private theorem pair_prepend {p a b : Fin n} {ys : List (Fin n)}
    (h : [a, b] <+ p :: ys) (ha : a ≠ p) : [p, a, b] <+ p :: ys := by
  rcases List.sublist_cons_iff.mp h with hd | ⟨xs, he, _⟩
  · exact hd.cons_cons p
  · exact (ha (List.cons.inj he).1).elim

private theorem pair_append {q a b : Fin n} {ys : List (Fin n)}
    (h : [a, b] <+ ys ++ [q]) (ha : a ≠ q) (hb : b ≠ q) : [a, b, q] <+ ys ++ [q] := by
  have hd := h.of_sublist_append_left (by simp [ha, hb])
  exact hd.append (List.Sublist.refl [q])

private theorem lower_secant_le_chord {p q a b : Fin n} {lower : List (Fin n)}
    (hx : XSorted P (p :: lower ++ [q])) (ht : CCW P (p :: lower ++ [q]))
    (hab : [a, b] <+ p :: lower ++ [q]) {x : ℝ}
    (hpx : (P.pt p).1 ≤ x) (hxq : x ≤ (P.pt q).1) :
    height (P.pt a) (P.pt b) x ≤ height (P.pt p) (P.pt q) x := by
  have hxAB := hx.lt_of_pair hab
  have hpq := hx.endpoints
  apply height_le_between _ _ _ _ hpq hpx hxq
  · rw [height_left]
    by_cases he : a = p
    · subst a
      rw [height_left]
    · have ho := ht p a b (pair_prepend hab he)
      rw [orient_cycle] at ho
      exact ((orient_pos_iff_above hxAB).mp ho).le
  · rw [height_right hpq.ne']
    by_cases he : b = q
    · subst b
      rw [height_right hxAB.ne']
    · have ha : a ≠ q := by
        intro haq
        subst a
        exact not_lt_of_ge (hx.bounds (hab.subset (by simp : b ∈ [q, b]))).2 hxAB
      have ho := ht a b q (pair_append hab ha he)
      exact ((orient_pos_iff_above hxAB).mp ho).le

private theorem upper_secant_gt_chord {p q a b : Fin n} {upper : List (Fin n)}
    (hx : XSorted P (p :: upper ++ [q])) (ht : CW P (p :: upper ++ [q]))
    (hab : [a, b] <+ upper) {x : ℝ} (hpx : (P.pt p).1 ≤ x) (hxq : x ≤ (P.pt q).1) :
    height (P.pt p) (P.pt q) x < height (P.pt a) (P.pt b) x := by
  have hpq := hx.endpoints
  have hxAB := hx.lt_of_pair ((hab.trans (List.sublist_append_left upper [q])).cons p)
  apply height_lt_between _ _ _ _ hpq hpx hxq
  · rw [height_left]
    have ho := ht p a b ((hab.trans (List.sublist_append_left upper [q])).cons_cons p)
    rw [orient_cycle] at ho
    exact (orient_neg_iff_below hxAB).mp ho
  · rw [height_right hpq.ne']
    have ho := ht a b q ((hab.append (List.Sublist.refl [q])).cons p)
    exact (orient_neg_iff_below hxAB).mp ho

private theorem triple_append_cases {a b c : Fin n} {l r : List (Fin n)}
    (h : [a, b, c] <+ l ++ r) :
    [a, b, c] <+ l ∨ ([a, b] <+ l ∧ c ∈ r) ∨ (a ∈ l ∧ [b, c] <+ r) ∨ [a, b, c] <+ r := by
  obtain ⟨xs, ys, hxy, hx, hy⟩ := List.sublist_append_iff.mp h
  cases xs with
  | nil => exact Or.inr (Or.inr (Or.inr (by simpa using hxy ▸ hy)))
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      exact Or.inr (Or.inr (Or.inl ⟨List.singleton_sublist.mp hx, hy⟩))
    | cons y xs =>
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hxy
        obtain ⟨rfl, rfl, rfl⟩ := hxy
        exact Or.inr (Or.inl ⟨hx, List.singleton_sublist.mp hy⟩)
      | cons z xs =>
        simp only [List.cons_append, List.cons.injEq] at hxy
        obtain ⟨rfl, rfl, rfl, hnil⟩ := hxy
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil.symm
        exact Or.inl hx

/-- Join the lower chain left-to-right and the interior of the upper chain right-to-left. -/
theorem StrictChains.ccw_join {p q : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) : CCW P ((p :: lower ++ [q]) ++ upper.reverse) := by
  intro a b c habc
  rcases triple_append_cases habc with ha | ⟨hab, hc⟩ | ⟨ha, hbc⟩ | ht
  · exact h.lowerTurns a b c ha
  · have hc' := List.mem_reverse.mp hc
    have hx := h.upperSorted.interior hc'
    refine (orient_pos_iff_above (h.lowerSorted.lt_of_pair hab)).mpr ?_
    exact (lower_secant_le_chord h.lowerSorted h.lowerTurns hab hx.1.le hx.2.le).trans_lt
      (h.upper_above hc')
  · have hcb : [c, b] <+ upper := by simpa using hbc.reverse
    have haX := h.lowerSorted.bounds ha
    have hxCB := h.upperSorted.lt_of_pair ((hcb.trans (List.sublist_append_left upper [q])).cons p)
    have haY : (P.pt a).2 ≤ height (P.pt p) (P.pt q) (P.pt a).1 := by
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [height_left]
      rcases List.mem_append.mp ha with ha | ha
      · exact (h.lower_below ha).le
      · have hea : a = q := by simpa using ha
        subst a
        rw [height_right h.lowerSorted.endpoints.ne']
    have hs := upper_secant_gt_chord h.upperSorted h.upperTurns hcb haX.1 haX.2
    have ho := (orient_neg_iff_below (c := P.pt a) hxCB).mpr (haY.trans_lt hs)
    rw [orient_cycle (P.pt a) (P.pt b) (P.pt c), orient_swap]
    exact neg_pos.mpr ho
  · have hu : upper.reverse <+ (p :: upper ++ [q]).reverse := by
      have hs : upper <+ p :: upper ++ [q] := (List.sublist_append_left _ _).cons p
      exact hs.reverse
    exact h.upperTurns.ccw_reverse a b c (ht.trans hu)

theorem StrictChains.nodup_join {p q : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) : ((p :: lower ++ [q]) ++ upper.reverse).Nodup := by
  apply List.nodup_append.mpr
  have hu : upper <+ p :: upper ++ [q] := (List.sublist_append_left _ _).cons p
  refine ⟨h.lowerSorted.nodup, List.nodup_reverse.mpr (h.upperSorted.nodup.sublist hu), ?_⟩
  intro z hl y hz he
  subst y
  have hz' := List.mem_reverse.mp hz
  have hx := h.upperSorted.interior hz'
  rcases List.mem_cons.mp hl with rfl | hl
  · exact hx.1.false
  rcases List.mem_append.mp hl with hl | hl
  · exact (not_lt_of_ge (h.lower_below hl).le) (h.upper_above hz')
  · have hzq : z = q := by simpa using hl
    subst z
    exact hx.2.false

theorem StrictChains.position_join {p q : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) (hsize : 3 ≤ ((p :: lower ++ [q]) ++ upper.reverse).length) :
    InConvexPosition (pts P ((p :: lower ++ [q]) ++ upper.reverse).toFinset) :=
  position_of_ccw h.ccw_join hsize

end ConvexLean
