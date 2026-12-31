import ConvexLean.MarkedRotation
import ConvexLean.TurnBounds
import ConvexLean.StartRuns
import ConvexLean.LocalPacking

/-! Convert finite hits into exact acceptance and restore the orientation
of a polygon recovered in a reflected run. -/

noncomputable section

namespace ConvexLean.ShortMark

open Cost (Counted)
open scoped List

variable {n : Nat}

def finite (mark : StartWindows.Mark n) : PackedCounts.Mark n :=
  ⟨mark.point, some mark.slope⟩

theorem finite_global_valid (P : Input n) (mark : StartWindows.Mark n)
    (hm : mark ∈ StartWindows.globalMarks P) : (finite mark).Valid P := by
  obtain ⟨a, _, b, _, hab, hGap, hmid⟩ := (StartWindows.globalMarks_mem P mark).mp hm
  intro t ht i j hne hs
  have he : mark.slope = t := Option.some.inj ht
  have hmem : t ∈ CrossingBound.pairSlopes P := by
    rw [← hs]
    exact CrossingBound.edgeSlope_mem_pairSlopes (P := P) (e := (i, j)) hne
  apply hGap t hmem
  rw [← he, hmid]
  constructor <;> linarith

private theorem trail_vertex_split {V : Type} {a u p v : V} {xs : List V}
    {pre post : List (Scan.Edge V)} (h : trail a xs = pre ++ (u, p) :: (p, v) :: post) :
    ∃ before after, a :: xs = before ++ u :: p :: v :: after := by
  induction pre generalizing a xs with
  | nil =>
    cases xs with
    | nil => simp [trail] at h
    | cons b xs =>
      cases xs with
      | nil => simp [trail] at h
      | cons c xs =>
        change (a, b) :: (b, c) :: trail c xs = (u, p) :: (p, v) :: post at h
        obtain ⟨hab, htail⟩ := List.cons.inj h
        obtain ⟨hbc, _⟩ := List.cons.inj htail
        exact ⟨[], xs, by simp [(Prod.mk.inj hab).1, (Prod.mk.inj hab).2, (Prod.mk.inj hbc).2]⟩
  | cons e pre ih =>
    cases xs with
    | nil => simp [trail] at h
    | cons b xs =>
      obtain ⟨_, htail⟩ := List.cons.inj h
      obtain ⟨before, after, he⟩ := ih htail
      exact ⟨a :: before, after, congrArg (List.cons a) he⟩

theorem finite_accepts_hit (P : Input n) {a b : Fin n} {lower upper : List (Fin n)}
    (hch : StrictChains P a b lower upper) (mark : StartWindows.Mark n)
    (hHit : StartWindows.HitsInternal P mark (trail a (lower ++ [b])))
    (hPos : InConvexPosition (pts P (StartWindows.boundary a b lower upper).toFinset)) :
    (finite mark).Accepts P (StartWindows.boundary a b lower upper).toFinset := by
  obtain ⟨_, pre, ⟨u, q₁⟩, ⟨q₂, v⟩, post, he, _, hq₁, hq₂, hIn, hOut⟩ := hHit
  change q₁ = mark.point at hq₁
  change q₂ = mark.point at hq₂
  subst q₁ q₂
  obtain ⟨before, after, hsplit⟩ := trail_vertex_split he
  have ht : [u, mark.point, v] <+ a :: lower ++ [b] := by
    change [u, mark.point, v] <+ a :: (lower ++ [b])
    rw [hsplit]
    exact (((List.nil_sublist after).cons_cons v).cons_cons mark.point |>.cons_cons u).trans
      (List.sublist_append_right before _)
  have hsorted := hch.lowerSorted.lt_of_triple ht
  have hu := hch.lowerSorted.bounds (ht.subset (by simp : u ∈ [u, mark.point, v]))
  have hv := hch.lowerSorted.bounds (ht.subset (by simp : v ∈ [u, mark.point, v]))
  have hpa : mark.point ≠ a := by
    intro heq
    rw [heq] at hsorted
    exact hsorted.1.not_ge hu.1
  have hpb : mark.point ≠ b := by
    intro heq
    rw [heq] at hsorted
    exact hsorted.2.not_ge hv.2
  have hp : mark.point ∈ lower := by
    have hm := ht.subset (by simp : mark.point ∈ [u, mark.point, v])
    simpa [hpa, hpb] using hm
  have hIn' : slope (P.pt u) (P.pt mark.point) < mark.slope := by
    simpa [ChainReplacement.key, Directions.edgeSlope] using hIn
  have hOut' : mark.slope < slope (P.pt mark.point) (P.pt v) := by
    simpa [ChainReplacement.key, Directions.edgeSlope] using hOut
  refine ⟨hPos, by simp [finite, StartWindows.boundary, hp], ?_⟩
  intro z hz hn
  have hz' := List.mem_toFinset.mp hz
  rw [StartWindows.boundary, List.mem_append, List.mem_reverse] at hz'
  have hzu : z ∈ a :: lower ++ [b] ∨ z ∈ a :: upper ++ [b] :=
    hz'.imp_right (fun h => by simp [h])
  exact marked_lower_unique_leftmost hch hp hsplit hIn' hOut' z hzu hn

private theorem inRun_reflected_ccw_iff (P : Input n) (vertices : List (Fin n)) :
    CCW (StartWindows.inRun P true) vertices ↔ CW P vertices := by
  have h (a b c : Fin n) :
      orient ((StartWindows.inRun P true).pt a) ((StartWindows.inRun P true).pt b)
          ((StartWindows.inRun P true).pt c) = -orient (P.pt a) (P.pt b) (P.pt c) :=
    orient_reflect ..
  simp only [CCW, CW, h, neg_pos]

theorem inRun_chainBound (P : Input n) (tag : Bool) {U : Nat} (hU : ChainBound P U) :
    ChainBound (StartWindows.inRun P tag) U := by
  cases tag with
  | false => exact hU
  | true =>
    intro vs hsort hturn
    change XSorted P vs at hsort
    apply hU vs hsort
    rcases hturn with hccw | hcw
    · exact Or.inr ((inRun_reflected_ccw_iff P vs).mp hccw)
    · apply Or.inl
      intro a b c hs
      have h := hcw a b c hs
      change orient (reflect (P.pt a)) (reflect (P.pt b)) (reflect (P.pt c)) < 0 at h
      rw [orient_reflect] at h
      exact neg_lt_zero.mp h

def restore (tag : Bool) (vertices : List (Fin n)) : List (Fin n) :=
  if tag then vertices.reverse else vertices

@[simp] theorem restore_length (tag : Bool) (vertices : List (Fin n)) :
    (restore tag vertices).length = vertices.length := by cases tag <;> simp [restore]

@[simp] theorem restore_toFinset (tag : Bool) (vertices : List (Fin n)) :
    (restore tag vertices).toFinset = vertices.toFinset := by cases tag <;> simp [restore]

theorem restore_nodup (tag : Bool) {vertices : List (Fin n)} (hn : vertices.Nodup) :
    (restore tag vertices).Nodup := by cases tag <;> simpa [restore] using hn

theorem restore_ccw (P : Input n) (tag : Bool) {vertices : List (Fin n)}
    (h : CCW (StartWindows.inRun P tag) vertices) : CCW P (restore tag vertices) := by
  cases tag with
  | false => exact h
  | true => exact ((inRun_reflected_ccw_iff P vertices).mp h).ccw_reverse

end ConvexLean.ShortMark
