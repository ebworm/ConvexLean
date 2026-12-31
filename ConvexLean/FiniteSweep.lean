import ConvexLean.FiniteDirections
import ConvexLean.FiniteMark
import ConvexLean.Turns

noncomputable section
namespace ConvexLean

open Scan (Edge Path)
variable {n : ℕ}

theorem position_framed_iff (P : Input n) (t : ℝ) (s : Finset (Fin n)) :
    InConvexPosition (pts (framed P t) s) ↔ InConvexPosition (pts P s) := by
  have he : pts (framed P t) s = frameMap t '' pts P s := by
    rw [pts, pts, Set.image_image]
    rfl
  rw [he]
  exact position_linear_image_iff _ (frame_injective _) _

theorem ccw_framed_iff (P : Input n) (t : ℝ) (vs : List (Fin n)) :
    CCW (framed P t) vs ↔ CCW P vs := by
  have he (a b c : Fin n) : orient ((framed P t).pt a) ((framed P t).pt b) ((framed P t).pt c) =
      orient (P.pt a) (P.pt b) (P.pt c) := orient_frame _ _ _ _
  simp only [CCW, he]

/-- An edge walk that returns to the marked vertex after one finite-cut turn. -/
def FiniteReturn (P : Input n) (t : ℝ) (p : Fin n) (es : List (Edge (Fin n))) : Prop :=
  (es.Pairwise (fun a b => Directions.finiteDirection P t a < Directions.finiteDirection P t b) ∧
    ∀ e ∈ es, e.1 ≠ e.2) ∧ Path p p es

theorem finiteReturn_iff_framed (P : Input n) (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) (p : Fin n)
    (es : List (Edge (Fin n))) :
    FiniteReturn P t p es ↔ Scan.Walk p (Directions.schedule (framed P t)) p es := by
  unfold FiniteReturn Scan.Walk
  rw [Directions.finite_selected_iff t hx ht]

theorem finiteScan_score_iff (P : Input n) (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t)
    (p : Fin n) (m : ℕ) :
    Scan.run p (Directions.schedule (framed P t)) p = some m ↔
      (∃ es, FiniteReturn P t p es ∧ es.length = m) ∧
        ∀ es, FiniteReturn P t p es → es.length ≤ m := by
  have hSafe := Directions.schedule_safe (framed_x_injective P t hx ht)
  rw [Scan.run_some_iff p _ hSafe p m]
  simp only [← finiteReturn_iff_framed P t hx ht p]

/-- Soundness of a finite cut, including the leftmost vertex in its frame. -/
theorem finiteSweep_sound (P : Input n) (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t)
    (p : Fin n) (es : List (Edge (Fin n))) (hw : FiniteReturn P t p es)
    (hlen : 3 ≤ es.length) :
    ((es.map Prod.fst).Nodup ∧ CCW P (es.map Prod.fst) ∧
      InConvexPosition (pts P (es.map Prod.fst).toFinset)) ∧
      p ∈ es.map Prod.fst ∧
      ∀ z ∈ es.map Prod.fst, z ≠ p → ((framed P t).pt p).1 < ((framed P t).pt z).1 := by
  have hWalk := (finiteReturn_iff_framed P t hx ht p es).mp hw
  obtain ⟨⟨hn, hc, hPos⟩, hp, hLeft⟩ :=
    sweep_sound_with_start (framed P t) (framed_x_injective P t hx ht) p es hWalk hlen
  exact ⟨⟨hn, (ccw_framed_iff P t _).mp hc, (position_framed_iff P t _).mp hPos⟩, hp, hLeft⟩

/-- Every convex-position choice with the marked vertex leftmost in the
    finite frame yields a return at that vertex, with exactly its vertices. -/
theorem finiteSweep_complete_at (P : Input n) (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t)
    (p : Fin n) (s : Finset (Fin n)) (hPos : InConvexPosition (pts P s)) (hSize : 3 ≤ s.card)
    (hp : p ∈ s) (hLeft : ∀ z ∈ s, z ≠ p → ((framed P t).pt p).1 < ((framed P t).pt z).1) :
    ∃ es, FiniteReturn P t p es ∧ (es.map Prod.fst).toFinset = s ∧ es.length = s.card := by
  obtain ⟨es, hw, hs, hl⟩ := sweep_complete_at (framed P t) (framed_x_injective P t hx ht)
    p s ((position_framed_iff P t s).mpr hPos) hSize hp hLeft
  exact ⟨es, (finiteReturn_iff_framed P t hx ht p es).mpr hw, hs, hl⟩

/-- At polygon thresholds the finite scan answers exactly the subset
    feasibility question for the marked frame. -/
theorem finiteScan_polygon_threshold_iff (P : Input n) (t : ℝ)
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t) (p : Fin n)
    (k : ℕ) (hk : 3 ≤ k) :
    Scan.Meets (Scan.run p (Directions.schedule (framed P t)) p) k ↔
      ∃ s : Finset (Fin n), InConvexPosition (pts P s) ∧ k ≤ s.card ∧ p ∈ s ∧
        ∀ z ∈ s, z ≠ p → ((framed P t).pt p).1 < ((framed P t).pt z).1 := by
  have hSafe := Directions.schedule_safe (framed_x_injective P t hx ht)
  rw [Scan.run_walk_spec p _ hSafe p k]
  constructor
  · rintro ⟨es, hw, hLen⟩
    have hReturn := (finiteReturn_iff_framed P t hx ht p es).mpr hw
    obtain ⟨⟨hn, _, hPos⟩, hp, hLeft⟩ := finiteSweep_sound P t hx ht p es hReturn (hk.trans hLen)
    have hCard : (es.map Prod.fst).toFinset.card = es.length := by
      rw [List.toFinset_card_of_nodup hn, List.length_map]
    exact ⟨(es.map Prod.fst).toFinset, hPos, hCard.symm ▸ hLen, List.mem_toFinset.mpr hp,
      fun z hz => hLeft z (List.mem_toFinset.mp hz)⟩
  · rintro ⟨s, hPos, hLen, hp, hLeft⟩
    obtain ⟨es, hw, _, hl⟩ := finiteSweep_complete_at P t hx ht p s hPos (hk.trans hLen) hp hLeft
    exact ⟨es, (finiteReturn_iff_framed P t hx ht p es).mp hw, hl.symm ▸ hLen⟩

/-- A finite mark hitting a lower chain supplies the required leftmost
    vertex without an additional geometric premise. -/
theorem finiteSweep_complete_hit {P : Input n} {t : ℝ}
    (hx : Function.Injective fun i => (P.pt i).1)
    (ht : ∀ i j, i ≠ j → slope (P.pt i) (P.pt j) ≠ t)
    {a b u p v : Fin n} {lower upper pre post : List (Fin n)}
    (hChains : StrictChains P a b lower upper)
    (hm : p ∈ lower) (hMarked : a :: lower ++ [b] = pre ++ u :: p :: v :: post)
    (hIn : slope (P.pt u) (P.pt p) < t) (hOut : t < slope (P.pt p) (P.pt v))
    (hLen : 3 ≤ ((a :: lower ++ [b]) ++ upper.reverse).length) :
    let s := ((a :: lower ++ [b]) ++ upper.reverse).toFinset
    ∃ es, FiniteReturn P t p es ∧ (es.map Prod.fst).toFinset = s ∧ es.length = s.card := by
  intro s
  apply finiteSweep_complete_at P t hx ht p s (hChains.position_join hLen)
  · rwa [List.toFinset_card_of_nodup hChains.nodup_join]
  · simp [s, hm]
  · intro z hz hNe
    apply marked_lower_unique_leftmost hChains hm hMarked hIn hOut z _ hNe
    have hz' : z ∈ (a :: lower ++ [b]) ++ upper.reverse := List.mem_toFinset.mp hz
    rcases List.mem_append.mp hz' with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_reverse.mp h)))

end ConvexLean
