import ConvexLean.Directions

/-! Splitting a one-turn return at its change of horizontal direction. -/
noncomputable section

namespace ConvexLean.Scan

variable {V : Type}

theorem Path.append_iff {p v : V} {first second : List (Edge V)} :
    Path p v (first ++ second) ↔ ∃ q, Path p q first ∧ Path q v second := by
  induction second using List.reverseRecOn generalizing v with
  | nil =>
    simp only [List.append_nil, Path.nil_iff]
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨q, h, he⟩ => he.symm ▸ h⟩
  | append_singleton second e ih =>
    rw [← List.append_assoc, Path.snoc_iff, ih]
    constructor
    · rintro ⟨rfl, q, h₁, h₂⟩
      exact ⟨q, h₁, h₂.take⟩
    · rintro ⟨q, h₁, h₂⟩
      obtain ⟨hv, hPrefix⟩ := Path.snoc_iff.mp h₂
      exact ⟨hv, q, h₁, hPrefix⟩

def flipEdge (e : Edge V) : Edge V := (e.2, e.1)

theorem Path.flip_reverse {p v : V} {es : List (Edge V)} (h : Path p v es) :
    Path v p (es.reverse.map flipEdge) := by
  induction es using List.reverseRecOn generalizing v with
  | nil =>
    obtain rfl := Path.nil_iff.mp h
    exact Path.nil _
  | append_singleton old e ih =>
    obtain ⟨hv, hPrefix⟩ := Path.snoc_iff.mp h
    subst v
    rw [List.reverse_append, List.map_append]
    apply Path.append_iff.mpr
    refine ⟨e.1, ?_, ih hPrefix⟩
    simpa [flipEdge] using (Path.nil e.2).take (e := flipEdge e)

theorem Path.end_lt_of_edges {p v : V} {es : List (Edge V)} (x : V → ℝ)
    (h : Path p v es) (hNonempty : es ≠ []) (hEdges : ∀ e ∈ es, x e.1 < x e.2) :
    x p < x v := by
  induction es using List.reverseRecOn generalizing v with
  | nil => exact (hNonempty rfl).elim
  | append_singleton old e ih =>
    obtain ⟨hv, hPrefix⟩ := Path.snoc_iff.mp h
    subst v
    have he := hEdges e (List.mem_append.mpr (Or.inr (by simp)))
    by_cases hOld : old = []
    · subst old
      obtain rfl := Path.nil_iff.mp hPrefix
      exact he
    · exact (ih hPrefix hOld fun f hf => hEdges f (List.mem_append.mpr (Or.inl hf))).trans he

end ConvexLean.Scan

namespace ConvexLean.Directions

open Scan (Edge Path flipEdge)

variable {n : ℕ}

def Rightward (P : Input n) (e : Edge (Fin n)) : Prop := (P.pt e.1).1 < (P.pt e.2).1
def Leftward (P : Input n) (e : Edge (Fin n)) : Prop := (P.pt e.2).1 < (P.pt e.1).1
def edgeSlope (P : Input n) (e : Edge (Fin n)) : ℝ := slope (P.pt e.1) (P.pt e.2)

theorem edgeSlope_flip (P : Input n) (e : Edge (Fin n)) :
    edgeSlope P (flipEdge e) = edgeSlope P e := slope_symm _ _

theorem rightward_or_leftward {P : Input n}
    (hx : Function.Injective fun i => (P.pt i).1) {e : Edge (Fin n)} (he : e.1 ≠ e.2) :
    Rightward P e ∨ Leftward P e :=
  lt_or_gt_of_ne (fun h => he (hx h))

theorem half_le_of_directionLT {P : Input n} {a b : Edge (Fin n)} (h : directionLT P a b) :
    half P a ≤ half P b :=
  (directionLT_iff.mp h).elim Nat.le_of_lt (fun h => h.1.le)

/-- A one-turn schedule with the downward cut has all rightward edges first. -/
theorem split_edges {P : Input n} {es : List (Edge (Fin n))}
    (hx : Function.Injective fun i => (P.pt i).1) (hOrd : es.Pairwise (directionLT P))
    (hNoLoop : ∀ e ∈ es, e.1 ≠ e.2) :
    ∃ rs ls, es = rs ++ ls ∧ (∀ e ∈ rs, Rightward P e) ∧ (∀ e ∈ ls, Leftward P e) := by
  induction es with
  | nil => exact ⟨[], [], rfl, fun e he => False.elim (List.not_mem_nil he),
      fun e he => False.elim (List.not_mem_nil he)⟩
  | cons a es ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hOrd
    rcases rightward_or_leftward hx (hNoLoop a (List.mem_cons_self ..)) with hRight | hLeft
    · obtain ⟨rs, ls, hes, hrs, hls⟩ :=
        ih hTail (fun e he => hNoLoop e (List.mem_cons_of_mem _ he))
      refine ⟨a :: rs, ls, by simp only [List.cons_append, hes], ?_, hls⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hRight
      · exact hrs e he
    · refine ⟨[], a :: es, rfl, fun e he => False.elim (List.not_mem_nil he), ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hLeft
      · rcases rightward_or_leftward hx (hNoLoop e (List.mem_cons_of_mem _ he)) with hr | hl
        · have hc := half_le_of_directionLT (hHead e he)
          rw [half_eq_zero.mpr hr, half_eq_one.mpr (show ¬ Rightward P a from hLeft.not_gt)] at hc
          omega
        · exact hl

theorem ordered_edges_slope_mono {P : Input n} {es : List (Edge (Fin n))}
    (hOrd : es.Pairwise (directionLT P)) {k : ℕ} (hHalf : ∀ e ∈ es, half P e = k) :
    es.Pairwise (fun a b => edgeSlope P a < edgeSlope P b) := by
  apply List.Pairwise.imp_of_mem ?_ hOrd
  intro a b ha hb hab
  rcases directionLT_iff.mp hab with hl | hs
  · rw [hHalf a ha, hHalf b hb] at hl
    exact (lt_irrefl _ hl).elim
  · exact hs.2

theorem slope_decreasing_flip_reverse {P : Input n} {es : List (Edge (Fin n))}
    (hOrd : es.Pairwise (fun a b => edgeSlope P a < edgeSlope P b)) :
    (es.reverse.map flipEdge).Pairwise (fun a b => edgeSlope P b < edgeSlope P a) := by
  rw [List.pairwise_map, List.pairwise_reverse]
  simpa only [edgeSlope_flip] using hOrd

/-- A nonempty return factors into two nonempty monotone paths sharing their
    horizontal extremes. Both path lists retain their execution order. -/
theorem split_return {P : Input n} {p : Fin n} {es : List (Edge (Fin n))}
    (hx : Function.Injective fun i => (P.pt i).1) (hOrd : es.Pairwise (directionLT P))
    (hNoLoop : ∀ e ∈ es, e.1 ≠ e.2) (hReturn : Path p p es) (hNonempty : es ≠ []) :
    ∃ q rs ls, es = rs ++ ls ∧ rs ≠ [] ∧ ls ≠ [] ∧
      Path p q rs ∧ Path q p ls ∧ (P.pt p).1 < (P.pt q).1 ∧
      (∀ e ∈ rs, Rightward P e) ∧ (∀ e ∈ ls, Leftward P e) ∧
      rs.Pairwise (fun a b => edgeSlope P a < edgeSlope P b) ∧
      ls.Pairwise (fun a b => edgeSlope P a < edgeSlope P b) := by
  obtain ⟨rs, ls, rfl, hrs, hls⟩ := split_edges hx hOrd hNoLoop
  obtain ⟨q, hRight, hLeft⟩ := Path.append_iff.mp hReturn
  have hr : rs ≠ [] := by
    intro he
    subst rs
    have hls' : ls ≠ [] := by simpa using hNonempty
    obtain rfl := Path.nil_iff.mp hRight
    have he := hLeft.end_lt_of_edges (fun i => -(P.pt i).1) hls'
      (fun e hm => neg_lt_neg (hls e hm))
    exact (lt_irrefl _ he)
  have hPeak := hRight.end_lt_of_edges (fun i => (P.pt i).1) hr hrs
  have hl : ls ≠ [] := by
    intro he
    subst ls
    have he := Path.nil_iff.mp hLeft
    rw [he] at hPeak
    exact (lt_irrefl _ hPeak)
  obtain ⟨hOrderR, hOrderL, _⟩ := List.pairwise_append.mp hOrd
  refine ⟨q, rs, ls, rfl, hr, hl, hRight, hLeft, hPeak, hrs, hls, ?_, ?_⟩
  · exact ordered_edges_slope_mono hOrderR (fun e he => half_eq_zero.mpr (hrs e he))
  · exact ordered_edges_slope_mono hOrderL (fun e he => half_eq_one.mpr (hls e he).not_gt)

end ConvexLean.Directions
