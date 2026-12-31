import ConvexLean.Chains
import ConvexLean.WalkSplit

noncomputable section
namespace ConvexLean

open scoped List

open Scan (Edge Path flipEdge)
open Directions (Rightward Leftward edgeSlope)
variable {n : ℕ} {P : Input n}

def trail {V : Type} (p : V) : List V → List (Edge V)
  | [] => []
  | q :: qs => (p, q) :: trail q qs

def lastFrom {V : Type} (p : V) : List V → V
  | [] => p
  | q :: qs => lastFrom q qs

@[simp] theorem lastFrom_append_singleton {V : Type} (p q : V) (vs : List V) :
    lastFrom p (vs ++ [q]) = q := by
  induction vs generalizing p with
  | nil => rfl
  | cons a as ih => exact ih a

theorem trail_append_singleton {V : Type} (p q : V) (vs : List V) :
    trail p (vs ++ [q]) = trail p vs ++ [(lastFrom p vs, q)] := by
  induction vs generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, trail, lastFrom, ih]

theorem trail_path {V : Type} (p : V) (vs : List V) :
    Path p (lastFrom p vs) (trail p vs) := by
  induction vs using List.reverseRecOn with
  | nil => exact Scan.Path.nil p
  | append_singleton xs q ih =>
    rw [lastFrom_append_singleton, trail_append_singleton]
    exact Scan.Path.take (e := (lastFrom p xs, q)) ih

theorem path_trail {V : Type} {p q : V} {es : List (Edge V)} (h : Path p q es) :
    trail p (es.map Prod.snd) = es ∧ lastFrom p (es.map Prod.snd) = q := by
  induction es using List.reverseRecOn generalizing q with
  | nil => exact ⟨rfl, (Scan.Path.nil_iff.mp h).symm⟩
  | append_singleton xs e ih =>
    obtain ⟨rfl, hp⟩ := Scan.Path.snoc_iff.mp h
    obtain ⟨he, hl⟩ := ih hp
    simp [trail_append_singleton, he, hl]

@[simp] theorem length_trail {V : Type} (p : V) (vs : List V) : (trail p vs).length = vs.length := by
  induction vs generalizing p with
  | nil => rfl
  | cons a as ih => simp [trail, ih]

theorem trail_xSorted {a : Fin n} {vs : List (Fin n)}
    (h : ∀ e ∈ trail a vs, (P.pt e.1).1 < (P.pt e.2).1) : XSorted P (a :: vs) := by
  induction vs generalizing a with
  | nil => exact List.pairwise_singleton _ _
  | cons b bs ih =>
    have hab := h (a, b) (by simp [trail])
    have ht := ih (a := b) (fun e he => h e (List.mem_cons_of_mem _ he))
    refine List.pairwise_cons.mpr ⟨?_, ht⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hab
    · exact hab.trans ((List.pairwise_cons.mp ht).1 _ hz)

private theorem lt_chord_of_edges {a b : Fin n} {vs : List (Fin n)} {k : ℝ}
    (hx : XSorted P (a :: vs)) (hb : b ∈ vs) (h : ∀ e ∈ trail a vs, k < edgeSlope P e) :
    k < slope (P.pt a) (P.pt b) := by
  induction vs generalizing a with
  | nil => simp at hb
  | cons c cs ih =>
    have hac := (List.pairwise_cons.mp hx).1 c (by simp)
    have hkac := h (a, c) (by simp [trail])
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hkac
    · have hxt := (List.pairwise_cons.mp hx).2
      have hcb := (List.pairwise_cons.mp hxt).1 b hb
      have hkcb := ih hxt hb (fun e he => h e (List.mem_cons_of_mem _ he))
      have he := slope_secant_sum hac hcb
      change k < slope (P.pt a) (P.pt c) at hkac
      by_contra! hn
      have h₁ := mul_lt_mul_of_pos_right hkac (sub_pos.mpr hac)
      have h₂ := mul_lt_mul_of_pos_right hkcb (sub_pos.mpr hcb)
      have h₃ := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr (hac.trans hcb).le)
      linarith

/-- Along a rightward trail, strict slope order forces every ordered triple to turn left. -/
theorem ccw_of_trail {a : Fin n} {vs : List (Fin n)} (hx : XSorted P (a :: vs))
    (h : (trail a vs).Pairwise fun e f => edgeSlope P e < edgeSlope P f) :
    CCW P (a :: vs) := by
  induction vs generalizing a with
  | nil =>
    intro x y z ht
    have hh := ht.length_le
    simp at hh
  | cons b bs ih =>
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp h
    obtain ⟨hxHead, hxTail⟩ := List.pairwise_cons.mp hx
    change XSorted P (b :: bs) at hxTail
    have htail := ih hxTail ht
    have hab := hxHead b (by simp)
    have hbound {z : Fin n} (hz : z ∈ bs) : slope (P.pt a) (P.pt b) < slope (P.pt b) (P.pt z) :=
      lt_chord_of_edges hxTail hz hs
    intro x y z hxyz
    rcases List.sublist_cons_iff.mp hxyz with hxyz | ⟨ys, he, hys⟩
    · exact htail x y z hxyz
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rcases List.sublist_cons_iff.mp hys with hleft | ⟨zs, he, hzs⟩
    · have hbyz := hleft.cons_cons b
      have hbx := hxTail.lt_of_triple hbyz
      have hay := hxHead y (List.mem_cons_of_mem b (hleft.subset (by simp)))
      have hsy := hbound (z := y) (hleft.subset (by simp))
      have hsz := (orient_pos_iff_slope_lt hbx.1 hbx.2).mp (htail b y z hbyz)
      exact (orient_pos_iff_slope_lt hay hbx.2).mpr ((slope_between hab hbx.1 hsy).2.trans hsz)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have hz := List.singleton_sublist.mp hzs
      exact (orient_pos_iff_slope_lt hab ((List.pairwise_cons.mp hxTail).1 _ hz)).mpr (hbound hz)

theorem mem_trail_split {V : Type} {a : V} {vs : List V} {e : Edge V} (he : e ∈ trail a vs) :
    ∃ pre post, a :: vs = pre ++ e.1 :: e.2 :: post := by
  induction vs generalizing a with
  | nil => simp [trail] at he
  | cons b bs ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨[], bs, rfl⟩
    · obtain ⟨pre, post, h⟩ := ih he
      exact ⟨a :: pre, post, congrArg (a :: ·) h⟩

theorem xSorted_trail {a : Fin n} {vs : List (Fin n)} (hx : XSorted P (a :: vs)) :
    ∀ e ∈ trail a vs, (P.pt e.1).1 < (P.pt e.2).1 := by
  intro e he
  obtain ⟨pre, post, h⟩ := mem_trail_split he
  have hs : [e.1, e.2] <+ a :: vs := by
    rw [h]
    exact (((List.nil_sublist post).cons_cons e.2).cons_cons e.1).trans (List.sublist_append_right pre _)
  exact hx.lt_of_pair hs

theorem trail_of_ccw {a : Fin n} {vs : List (Fin n)} (hx : XSorted P (a :: vs))
    (h : CCW P (a :: vs)) : (trail a vs).Pairwise fun e f => edgeSlope P e < edgeSlope P f := by
  induction vs generalizing a with
  | nil => exact List.Pairwise.nil
  | cons b bs ih =>
    have hab := (List.pairwise_cons.mp hx).1 b (by simp)
    have hxt : XSorted P (b :: bs) := (List.pairwise_cons.mp hx).2
    have ht : CCW P (b :: bs) := fun x y z ht => h x y z (ht.cons _)
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hxt ht⟩
    intro e he
    obtain ⟨pre, post, heq⟩ := mem_trail_split he
    cases pre with
    | nil =>
      obtain ⟨hb, hbs⟩ := List.cons.inj heq
      subst b
      subst bs
      have hbc := (List.pairwise_cons.mp hxt).1 e.2 (by simp)
      exact (orient_pos_iff_slope_lt hab hbc).mp (h a e.1 e.2
        (((List.nil_sublist post).cons_cons e.2).cons_cons e.1 |>.cons_cons a))
    | cons c pre =>
      obtain ⟨_, hbs⟩ := List.cons.inj heq
      have hpair : [e.1, e.2] <+ bs := by
        rw [hbs]
        exact (((List.nil_sublist post).cons_cons e.2).cons_cons e.1).trans (List.sublist_append_right pre _)
      have habe : [a, b, e.1] <+ a :: b :: bs :=
        ((List.singleton_sublist.mpr (hpair.subset (by simp))).cons_cons b).cons_cons a
      have hbef : [b, e.1, e.2] <+ b :: bs := hpair.cons_cons b
      have h₁ := hx.lt_of_triple habe
      have h₂ := hxt.lt_of_triple hbef
      exact ((orient_pos_iff_slope_lt h₁.1 h₁.2).mp (h _ _ _ habe)).trans
        ((orient_pos_iff_slope_lt h₂.1 h₂.2).mp (ht _ _ _ hbef))

@[simp] theorem trail_destinations {V : Type} (p : V) (vs : List V) :
    (trail p vs).map Prod.snd = vs := by
  induction vs generalizing p with
  | nil => rfl
  | cons a as ih => simp [trail, ih]

@[simp] theorem trail_sources {V : Type} (p q : V) (vs : List V) :
    (trail p (vs ++ [q])).map Prod.fst = p :: vs := by
  induction vs generalizing p with
  | nil => rfl
  | cons a as ih => simp [trail, ih]

theorem path_middle {V : Type} {p q : V} {es : List (Edge V)} (h : Path p q es)
    (hne : es ≠ []) : ∃ vs, es = trail p (vs ++ [q]) := by
  cases es using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton xs e =>
    obtain ⟨rfl, _⟩ := Scan.Path.snoc_iff.mp h
    exact ⟨xs.map Prod.snd, by simpa using (path_trail h).1.symm⟩

private def reflected (P : Input n) : Input n where
  pt a := reflect (P.pt a)
  distinct := reflect_injective.comp P.distinct

private theorem reflected_slope (P : Input n) (e : Edge (Fin n)) :
    edgeSlope (reflected P) e = -edgeSlope P e := by
  unfold edgeSlope reflected slope reflect
  rw [show - (P.pt e.2).2 - - (P.pt e.1).2 = -((P.pt e.2).2 - (P.pt e.1).2) by ring,
    neg_div]

private theorem reflected_ccw_iff {P : Input n} {vs : List (Fin n)} :
    CCW (reflected P) vs ↔ CW P vs := by
  have he (a b c : Fin n) :
      orient ((reflected P).pt a) ((reflected P).pt b) ((reflected P).pt c) =
        -orient (P.pt a) (P.pt b) (P.pt c) := orient_reflect ..
  simp only [CCW, CW, he, neg_pos]

theorem cw_of_decreasing_trail {a : Fin n} {vs : List (Fin n)} (hx : XSorted P (a :: vs))
    (h : (trail a vs).Pairwise fun e f => edgeSlope P f < edgeSlope P e) :
    CW P (a :: vs) := by
  apply reflected_ccw_iff.mp
  apply ccw_of_trail (P := reflected P) hx
  exact h.imp (fun hlt => by simpa only [reflected_slope, neg_lt_neg_iff] using hlt)

private theorem left_reverse_right {P : Input n} {es : List (Edge (Fin n))}
    (h : ∀ e ∈ es, Leftward P e) : ∀ e ∈ es.reverse.map flipEdge, Rightward P e := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact h f (List.mem_reverse.mp hf)

private theorem right_reverse_left {P : Input n} {es : List (Edge (Fin n))}
    (h : ∀ e ∈ es, Rightward P e) : ∀ e ∈ es.reverse.map flipEdge, Leftward P e := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact h f (List.mem_reverse.mp hf)

private theorem join_leftmost {p q z : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) (hz : z ∈ (p :: lower ++ [q]) ++ upper.reverse)
    (hne : z ≠ p) : (P.pt p).1 < (P.pt z).1 := by
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact (hne rfl).elim
    · exact (List.pairwise_cons.mp h.lowerSorted).1 z hz
  · exact (h.upperSorted.interior (List.mem_reverse.mp hz)).1

/-- A returning walk of at least three edges gives a counterclockwise polygon
    whose start is the unique leftmost vertex. -/
theorem sweep_sound_with_start (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (p : Fin n) (es : List (Edge (Fin n))) (hw : Scan.Walk p (Directions.schedule P) p es)
    (hlen : 3 ≤ es.length) :
    ((es.map Prod.fst).Nodup ∧ CCW P (es.map Prod.fst) ∧
      InConvexPosition (pts P (es.map Prod.fst).toFinset)) ∧
    p ∈ es.map Prod.fst ∧ ∀ z ∈ es.map Prod.fst, z ≠ p → (P.pt p).1 < (P.pt z).1 := by
  obtain ⟨⟨hDir, hLoop⟩, hPath⟩ := Directions.schedule_walk_iff.mp hw
  have hne : es ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨q, rs, ls, rfl, hr, hl, hR, hL, _, hRight, hLeft, hRsort, hLsort⟩ :=
    Directions.split_return hx hDir hLoop hPath hne
  have hRev : ls.reverse.map flipEdge ≠ [] := by simpa using hl
  obtain ⟨lower, heR⟩ := path_middle hR hr
  obtain ⟨upper, heL⟩ := path_middle hL.flip_reverse hRev
  have hxtR : XSorted P (p :: lower ++ [q]) := trail_xSorted (heR ▸ hRight)
  have hxtL : XSorted P (p :: upper ++ [q]) := trail_xSorted (heL ▸ left_reverse_right hLeft)
  have hOrdL := heL ▸ Directions.slope_decreasing_flip_reverse hLsort
  have hOrdL' : (trail p (upper ++ [q])).Pairwise
      (fun e f => edgeSlope (reflected P) e < edgeSlope (reflected P) f) := by
    exact hOrdL.imp (fun h => by simpa only [reflected_slope, neg_lt_neg_iff] using h)
  have hChain : StrictChains P p q lower upper :=
    ⟨hxtR, hxtL, ccw_of_trail hxtR (heR ▸ hRsort),
      reflected_ccw_iff.mp (ccw_of_trail (P := reflected P) hxtL hOrdL')⟩
  have hflip : (ls.reverse.map flipEdge).map Prod.snd = (ls.map Prod.fst).reverse := by
    simp [List.map_reverse, List.map_map, flipEdge, Function.comp_def]
  have hSrcL : ls.map Prod.fst = q :: upper.reverse := by
    rw [heL, trail_destinations] at hflip
    simpa using (congrArg List.reverse hflip).symm
  have hSrc : (rs ++ ls).map Prod.fst = (p :: lower ++ [q]) ++ upper.reverse := by
    simp [heR, hSrcL, List.append_assoc]
  have hlen' : 3 ≤ ((p :: lower ++ [q]) ++ upper.reverse).length := by
    rw [← hSrc, List.length_map]
    exact hlen
  rw [hSrc]
  exact ⟨⟨hChain.nodup_join, hChain.ccw_join, hChain.position_join hlen'⟩,
    by simp, fun _ hz hn => join_leftmost hChain hz hn⟩

theorem sweep_sound (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (p : Fin n) (es : List (Edge (Fin n))) (hw : Scan.Walk p (Directions.schedule P) p es)
    (hlen : 3 ≤ es.length) :
    (es.map Prod.fst).Nodup ∧ CCW P (es.map Prod.fst) ∧
      InConvexPosition (pts P (es.map Prod.fst).toFinset) :=
  (sweep_sound_with_start P hx p es hw hlen).1

/-- Every convex-position choice of at least three points is examined by the sweep
    starting at its leftmost vertex. -/
theorem sweep_complete_with_start (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (s : Finset (Fin n)) (hpos : InConvexPosition (pts P s)) (hsize : 3 ≤ s.card) :
    ∃ p es, Scan.Walk p (Directions.schedule P) p es ∧ (es.map Prod.fst).toFinset = s ∧
      es.length = s.card ∧ p ∈ s ∧ ∀ z ∈ s, z ≠ p → (P.pt p).1 < (P.pt z).1 := by
  obtain ⟨p, q, lower, upper, hCh, hSet⟩ := position_split_chains P s hx hpos (by omega)
  let rs := trail p (lower ++ [q])
  let up := trail p (upper ++ [q])
  let ls := up.reverse.map flipEdge
  have hRight : ∀ e ∈ rs, Rightward P e := xSorted_trail hCh.lowerSorted
  have hUp : ∀ e ∈ up, Rightward P e := xSorted_trail hCh.upperSorted
  have hLeft : ∀ e ∈ ls, Leftward P e := right_reverse_left hUp
  have hRs : rs.Pairwise (fun e f => edgeSlope P e < edgeSlope P f) :=
    trail_of_ccw hCh.lowerSorted hCh.lowerTurns
  have hUpS := trail_of_ccw (P := reflected P) hCh.upperSorted
    (reflected_ccw_iff.mpr hCh.upperTurns)
  have hUpS' : up.Pairwise (fun e f => edgeSlope P f < edgeSlope P e) := by
    exact hUpS.imp (fun h => by simpa only [reflected_slope, neg_lt_neg_iff] using h)
  have hLs : ls.Pairwise (fun e f => edgeSlope P e < edgeSlope P f) := by
    unfold ls
    rw [List.pairwise_map, List.pairwise_reverse]
    simpa only [Directions.edgeSlope_flip] using hUpS'
  have hRsDir : rs.Pairwise (Directions.directionLT P) := by
    apply List.Pairwise.imp_of_mem ?_ hRs
    intro a b ha hb hab
    exact Directions.directionLT_iff.mpr (Or.inr
      ⟨(Directions.half_eq_zero.mpr (hRight a ha)).trans
        (Directions.half_eq_zero.mpr (hRight b hb)).symm, hab⟩)
  have hLsDir : ls.Pairwise (Directions.directionLT P) := by
    apply List.Pairwise.imp_of_mem ?_ hLs
    intro a b ha hb hab
    exact Directions.directionLT_iff.mpr (Or.inr
      ⟨(Directions.half_eq_one.mpr (hLeft a ha).not_gt).trans
        (Directions.half_eq_one.mpr (hLeft b hb).not_gt).symm, hab⟩)
  have hDir : (rs ++ ls).Pairwise (Directions.directionLT P) := by
    refine List.pairwise_append.mpr ⟨hRsDir, hLsDir, ?_⟩
    intro a ha b hb
    apply Directions.directionLT_iff.mpr
    left
    rw [Directions.half_eq_zero.mpr (hRight a ha), Directions.half_eq_one.mpr (hLeft b hb).not_gt]
    exact Nat.zero_lt_one
  have hLoop : ∀ e ∈ rs ++ ls, e.1 ≠ e.2 := by
    intro e he hEq
    rcases List.mem_append.mp he with he | he
    · have hLt := hRight e he
      unfold Rightward at hLt
      simp [hEq] at hLt
    · have hLt := hLeft e he
      unfold Leftward at hLt
      simp [hEq] at hLt
  have hrPath : Path p q rs := by simpa [rs] using trail_path p (lower ++ [q])
  have huPath : Path p q up := by simpa [up] using trail_path p (upper ++ [q])
  have hPath : Path p p (rs ++ ls) := Scan.Path.append_iff.mpr ⟨q, hrPath, huPath.flip_reverse⟩
  have hSrc : (rs ++ ls).map Prod.fst = (p :: lower ++ [q]) ++ upper.reverse := by
    simp [rs, ls, up, List.map_reverse, List.map_map, flipEdge, Function.comp_def, List.append_assoc]
  have hCard := List.toFinset_card_of_nodup hCh.nodup_join
  rw [hSet, ← hSrc, List.length_map] at hCard
  refine ⟨p, rs ++ ls, Directions.schedule_walk_iff.mpr ⟨⟨hDir, hLoop⟩, hPath⟩,
    by rw [hSrc, hSet], hCard.symm, ?_, ?_⟩
  · rw [← hSet]
    simp
  · intro z hz hne
    rw [← hSet, List.mem_toFinset] at hz
    exact join_leftmost hCh hz hne

theorem sweep_complete (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (s : Finset (Fin n)) (hpos : InConvexPosition (pts P s)) (hsize : 3 ≤ s.card) :
    ∃ p es, Scan.Walk p (Directions.schedule P) p es ∧ s.card ≤ es.length := by
  obtain ⟨p, es, hw, _, hLen, _, _⟩ := sweep_complete_with_start P hx s hpos hsize
  exact ⟨p, es, hw, hLen.ge⟩

theorem sweep_complete_at (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (p : Fin n) (s : Finset (Fin n)) (hpos : InConvexPosition (pts P s)) (hsize : 3 ≤ s.card)
    (hp : p ∈ s) (hleft : ∀ z ∈ s, z ≠ p → (P.pt p).1 < (P.pt z).1) :
    ∃ es, Scan.Walk p (Directions.schedule P) p es ∧ (es.map Prod.fst).toFinset = s ∧
      es.length = s.card := by
  obtain ⟨q, es, hw, hSet, hLen, hq, hqleft⟩ := sweep_complete_with_start P hx s hpos hsize
  have he : p = q := by
    by_contra hne
    exact (lt_asymm (hleft q hq (fun he => hne he.symm))) (hqleft p hp hne)
  subst q
  exact ⟨es, hw, hSet, hLen⟩

end ConvexLean
