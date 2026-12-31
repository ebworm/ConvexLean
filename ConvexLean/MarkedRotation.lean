import ConvexLean.PackedWindows
import ConvexLean.FiniteSweep
import Mathlib.Data.List.TakeWhile

/-! The marked window has the same strict selections as the one-turn
schedule in its supporting frame. -/

namespace ConvexLean.PackedCounts

open Directions (direction finiteDirection finiteDirection_rotate schedule)
open Prod.Lex
open scoped List

variable {n : Nat}

private theorem schedule_no_loop {P : Input n} {b : List (Scan.Edge (Fin n))} {e : Scan.Edge (Fin n)}
    (hb : b ∈ schedule P) (he : e ∈ b) : e.1 ≠ e.2 :=
  Directions.mem_allEdges.mp
    ((Directions.schedule_flatten_perm P).mem_iff.mp (List.mem_flatten.mpr ⟨b, hb, he⟩))

private theorem blockBefore_iff {P : Input n} (t : ℝ)
    (hgap : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t)
    {b : List (Scan.Edge (Fin n))} {e : Scan.Edge (Fin n)} (hb : b ∈ schedule P) (he : e ∈ b) :
    blockBefore P (some t) b ↔ direction P e < toLex (0, t) := by
  cases b with
  | nil => simp at he
  | cons a bs =>
    have heq := (Directions.schedule_grouped P).homogeneous (a :: bs) hb a (List.mem_cons_self ..) e he
    have hne : direction P e ≠ toLex (0, t) := by
      intro ht
      have ht' : (Directions.half P e, slope (P.pt e.1) (P.pt e.2)) = (0, t) := toLex_inj.mp ht
      exact hgap _ _ (schedule_no_loop hb he) (congrArg Prod.snd ht')
    change decide (¬toLex (0, t) < direction P a) = true ↔ _
    rw [decide_eq_true_eq, heq, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩

private theorem no_later_before {A : Type} (p : A → Bool) (items : List A)
    (horder : items.Pairwise (fun a b => p b → p a)) {a : A}
    (ha : a ∈ items.dropWhile p) : ¬ p a := by
  induction items with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hcross, htail⟩ := List.pairwise_cons.mp horder
    by_cases hx : p x
    · rw [List.dropWhile_cons_of_pos hx] at ha
      exact ih htail ha
    · rw [List.dropWhile_cons_of_neg hx] at ha
      rcases List.mem_cons.mp ha with rfl | has
      · exact hx
      · exact fun hp => hx (hcross a has hp)

theorem markedGroups_finite_grouped (P : Input n) (p : Fin n) (t : ℝ)
    (hgap : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) :
    Directions.Grouped (finiteDirection P t) (markedGroups P ⟨p, some t⟩) := by
  let before := blockBefore P (some t)
  let pre := (schedule P).takeWhile before
  let post := (schedule P).dropWhile before
  have hg := Directions.schedule_grouped P
  have hpSub : pre <+ schedule P := List.takeWhile_sublist before
  have hsSub : post <+ schedule P := List.dropWhile_sublist before
  have hp (b) (hb : b ∈ pre) (e) (he : e ∈ b) : direction P e < toLex (0, t) :=
    (blockBefore_iff t hgap (hpSub.subset hb) he).mp (List.mem_takeWhile_imp hb)
  have hmono : (schedule P).Pairwise (fun a b => before b → before a) := by
    apply List.Pairwise.imp_of_mem _ hg.ordered
    intro a b ha hb hab hBefore
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil a (fun hn => hg.nonempty (hn ▸ ha))
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil b (fun hn => hg.nonempty (hn ▸ hb))
    exact (blockBefore_iff t hgap ha hu).mpr
      ((hab u hu v hv).trans ((blockBefore_iff t hgap hb hv).mp hBefore))
  have hs (b) (hb : b ∈ post) (e) (he : e ∈ b) : ¬direction P e < toLex (0, t) := fun he' =>
    no_later_before before (schedule P) hmono hb ((blockBefore_iff t hgap (hsSub.subset hb) he).mpr he')
  have hsub : post ++ pre ⊆ schedule P := by
    intro b hb
    exact (List.mem_append.mp hb).elim (fun h => hsSub.subset h) (fun h => hpSub.subset h)
  change Directions.Grouped (finiteDirection P t) (post ++ pre)
  refine ⟨fun h => hg.nonempty (hsub h), ?_, ?_⟩
  · intro b hb e he f hf
    simp only [finiteDirection_rotate, hg.homogeneous b (hsub hb) e he f hf]
  · apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · apply List.Pairwise.imp_of_mem _ (hg.ordered.sublist hsSub)
      intro a b ha hb hab e he f hf
      simpa [finiteDirection_rotate, hs a ha e he, hs b hb f hf, Prod.Lex.toLex_lt_toLex] using
        hab e he f hf
    · apply List.Pairwise.imp_of_mem _ (hg.ordered.sublist hpSub)
      intro a b ha hb hab e he f hf
      simpa [finiteDirection_rotate, hp a ha e he, hp b hb f hf, Prod.Lex.toLex_lt_toLex] using
        hab e he f hf
    · intro a ha b hb e he f hf
      simp [finiteDirection_rotate, hs a ha e he, hp b hb f hf, Prod.Lex.toLex_lt_toLex]

theorem markedGroups_flatten_perm (P : Input n) (mark : Mark n) :
    (markedGroups P mark).flatten.Perm (schedule P).flatten := by
  let pre := (schedule P).takeWhile (blockBefore P mark.slope)
  let post := (schedule P).dropWhile (blockBefore P mark.slope)
  change List.Perm (post ++ pre).flatten (schedule P).flatten
  have he : pre ++ post = schedule P := List.takeWhile_append_dropWhile
  have hp : List.Perm (post ++ pre).flatten (pre ++ post).flatten := by
    simp only [List.flatten_append]
    exact List.perm_append_comm
  exact he ▸ hp

theorem markedGroups_finite_selected_iff (P : Input n) (p : Fin n) (t : ℝ)
    (hx : Function.Injective (fun i => (P.pt i).1))
    (hgap : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) {es : List (Scan.Edge (Fin n))} :
    Scan.Selected (markedGroups P ⟨p, some t⟩) es ↔ Scan.Selected (schedule (framed P t)) es := by
  rw [Directions.selected_iff_ordered (markedGroups_finite_grouped P p t hgap),
    Directions.finite_selected_iff t hx hgap]
  have hperm := (markedGroups_flatten_perm P ⟨p, some t⟩).trans (Directions.schedule_flatten_perm P)
  constructor
  · rintro ⟨hord, hmem⟩
    exact ⟨hord, fun e he => Directions.mem_allEdges.mp (hperm.mem_iff.mp (hmem he))⟩
  · rintro ⟨hord, hmem⟩
    exact ⟨hord, fun e he => hperm.mem_iff.mpr (Directions.mem_allEdges.mpr (hmem e he))⟩

theorem markedGroups_initial (P : Input n) (p : Fin n) :
    markedGroups P ⟨p, none⟩ = schedule P := by
  unfold markedGroups
  cases he : schedule P with
  | nil => rfl
  | cons b bs =>
    cases b with
    | nil => exact ((Directions.schedule_grouped P).nonempty (he ▸ List.mem_cons_self ..)).elim
    | cons e es => simp [blockBefore, cutBefore]

theorem markedGroups_safe (P : Input n) (mark : Mark n)
    (hx : Function.Injective (fun i => (P.pt i).1)) :
    ∀ b ∈ markedGroups P mark, Scan.Safe b := by
  intro b hb
  rw [markedGroups, List.mem_append] at hb
  exact Directions.schedule_safe hx b
    (hb.elim (fun h => (List.dropWhile_sublist _).subset h)
      (fun h => (List.takeWhile_sublist _).subset h))

noncomputable def Mark.frame (mark : Mark n) (P : Input n) : Input n :=
  match mark.slope with
  | none => P
  | some t => framed P t

def Mark.Valid (mark : Mark n) (P : Input n) : Prop :=
  ∀ t, mark.slope = some t → ∀ i j, i ≠ j → ConvexLean.slope (P.pt i) (P.pt j) ≠ t

def Mark.Accepts (mark : Mark n) (P : Input n) (s : Finset (Fin n)) : Prop :=
  InConvexPosition (pts P s) ∧ mark.point ∈ s ∧
    ∀ z ∈ s, z ≠ mark.point → ((mark.frame P).pt mark.point).1 < ((mark.frame P).pt z).1

theorem markedWalk_sound (P : Input n) (mark : Mark n)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hvalid : mark.Valid P)
    (es : List (Scan.Edge (Fin n))) (hw : Scan.Walk mark.point (markedGroups P mark) mark.point es)
    (hl : 3 ≤ es.length) :
    (es.map Prod.fst).Nodup ∧ CCW P (es.map Prod.fst) ∧ mark.Accepts P (es.map Prod.fst).toFinset := by
  obtain ⟨p, cut⟩ := mark
  have hs : ((es.map Prod.fst).Nodup ∧ CCW P (es.map Prod.fst) ∧
      InConvexPosition (pts P (es.map Prod.fst).toFinset)) ∧
      p ∈ es.map Prod.fst ∧
      ∀ z ∈ es.map Prod.fst, z ≠ p →
        ((Mark.mk p cut |>.frame P).pt p).1 < ((Mark.mk p cut |>.frame P).pt z).1 := by
    cases cut with
    | none =>
      rw [markedGroups_initial] at hw
      exact sweep_sound_with_start P hx p es hw hl
    | some t =>
      have ht := hvalid t rfl
      have hf : Scan.Walk p (schedule (framed P t)) p es :=
        ⟨(markedGroups_finite_selected_iff P p t hx ht).mp hw.1, hw.2⟩
      exact finiteSweep_sound P t hx ht p es ((finiteReturn_iff_framed P t hx ht p es).mpr hf) hl
  obtain ⟨⟨hn, hc, hpos⟩, hp, hleft⟩ := hs
  exact ⟨hn, hc, hpos, List.mem_toFinset.mpr hp,
    fun z hz => hleft z (List.mem_toFinset.mp hz)⟩

theorem markedWalk_complete (P : Input n) (mark : Mark n)
    (hx : Function.Injective (fun i => (P.pt i).1)) (hvalid : mark.Valid P)
    (s : Finset (Fin n)) (hs : mark.Accepts P s) (hl : 3 ≤ s.card) :
    ∃ es, Scan.Walk mark.point (markedGroups P mark) mark.point es ∧
      (es.map Prod.fst).toFinset = s ∧ es.length = s.card := by
  obtain ⟨p, cut⟩ := mark
  obtain ⟨hpos, hp, hleft⟩ := hs
  cases cut with
  | none =>
    rw [markedGroups_initial]
    exact sweep_complete_at P hx p s hpos hl hp hleft
  | some t =>
    have ht := hvalid t rfl
    obtain ⟨es, hret, hset, hlen⟩ := finiteSweep_complete_at P t hx ht p s hpos hl hp hleft
    have hw := (finiteReturn_iff_framed P t hx ht p es).mp hret
    exact ⟨es, ⟨(markedGroups_finite_selected_iff P p t hx ht).mpr hw.1, hw.2⟩, hset, hlen⟩

end ConvexLean.PackedCounts
