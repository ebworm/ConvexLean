import ConvexLean.CommonSupport
import ConvexLean.Boundary

/-! Application of the common lower support to the two chains at a crossing. -/

namespace ConvexLean.CrossingBound

open scoped List
open ChainReplacement (Increasing)
open Directions (Rightward edgeSlope)

variable {n : ℕ} {P : Input n}

private theorem trail_split {a : Fin n} {vs : List (Fin n)} {u v : Fin n} (h : (u, v) ∈ trail a vs) :
    ∃ pre post : List (Fin n), a :: vs = pre ++ u :: v :: post := by
  induction vs generalizing a with
  | nil => simp [trail] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with he | ht
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨[], bs, rfl⟩
    · obtain ⟨pre, post, hs⟩ := ih ht
      exact ⟨a :: pre, post, congrArg (List.cons a) hs⟩

def chainVertices (s : Fin n) (es : List (Edge n)) : Finset (Fin n) :=
  (s :: es.map Prod.snd).toFinset

private theorem chain_edge_split {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e : Edge n} (he : e ∈ es) :
    ∃ pre post, s :: es.map Prod.snd = pre ++ e.1 :: e.2 :: post := by
  obtain ⟨u, v⟩ := e
  exact trail_split ((path_trail h.path).1.symm ▸ he)

theorem chain_edge_vertices {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e : Edge n} (he : e ∈ es) : e.1 ∈ chainVertices s es ∧ e.2 ∈ chainVertices s es := by
  obtain ⟨pre, post, ht⟩ := chain_edge_split h he
  change e.1 ∈ (s :: es.map Prod.snd).toFinset ∧ e.2 ∈ (s :: es.map Prod.snd).toFinset
  simp [ht]

theorem chain_edge_no_vertex_inside {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e : Edge n} (he : e ∈ es) {x : ℝ} (ha : (P.pt e.1).1 < x) (hb : x < (P.pt e.2).1) :
    ∀ z ∈ chainVertices s es, (P.pt z).1 ≠ x := by
  obtain ⟨pre, post, ht⟩ := chain_edge_split h he
  have hx := h.vertex_order
  rw [ht] at hx
  intro z hz
  change z ∈ (s :: es.map Prod.snd).toFinset at hz
  rw [ht, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_cons] at hz
  rcases hz with hPre | rfl | rfl | hPost
  · exact (((List.pairwise_append.mp hx).2.2 z hPre e.1 (by simp)).trans ha).ne
  · exact ha.ne
  · exact hb.ne'
  · have hPost' := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_append.mp hx).2.1).2).1 z hPost
    exact (hb.trans hPost').ne'

theorem chain_edge_supports {s t : Fin n} {es : List (Edge n)} (h : Increasing P s t es)
    {e : Edge n} (he : e ∈ es) : SupportsBelow P (chainVertices s es) e.1 e.2 := by
  obtain ⟨pre, post, ht⟩ := chain_edge_split h he
  have hCCW := h.vertex_ccw
  rw [ht] at hCCW
  intro z hz
  change z ∈ (s :: es.map Prod.snd).toFinset at hz
  rw [ht, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_cons] at hz
  have hRight := h.rightward e he
  rcases hz with hPre | rfl | rfl | hPost
  · exact ((orient_pos_iff_above hRight).mp
      (ccw_edge_support hCCW (by simp) (List.mem_append_right post hPre))).le
  · exact (height_left _ _).le
  · exact (height_right hRight.ne').le
  · exact ((orient_pos_iff_above hRight).mp
      (ccw_edge_support hCCW (by simp) (List.mem_append_left pre hPost))).le

private theorem slope_contact_left {a b p q : Point} {x : ℝ} (hp : p.1 < x)
    (hAt : height a b p.1 ≤ height p q p.1) (hBelow : height p q x < height a b x) :
    slope p q < slope a b := by
  by_contra! hn
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sub_nonneg.mpr hp.le)
  unfold height at hAt hBelow
  nlinarith only [hAt, hBelow, h]

private theorem slope_contact_right {a b p q : Point} {x : ℝ} (hq : x < q.1)
    (hAt : height a b q.1 ≤ height p q q.1) (hBelow : height p q x < height a b x) :
    slope a b < slope p q := by
  by_contra! hn
  have h := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hq.le)
  unfold height at hAt hBelow
  nlinarith only [hAt, hBelow, h]

theorem common_support_of_crossing {pA qA pB qB : Fin n} {as bs : List (Edge n)}
    (hA : Increasing P pA qA as) (hB : Increasing P pB qB bs) {e f : Edge n}
    (he : e ∈ as) (hf : f ∈ bs) (hCross : Crosses P e f) (hAngle : edgeSlope P f < edgeSlope P e) :
    ∃ x : ℝ, ∃ p q : Fin n,
      (P.pt p).1 < x ∧ x < (P.pt q).1 ∧
      (P.pt e.1).1 < x ∧ x < (P.pt e.2).1 ∧ (P.pt f.1).1 < x ∧ x < (P.pt f.2).1 ∧
      height (P.pt e.1) (P.pt e.2) x = height (P.pt f.1) (P.pt f.2) x ∧
      p ∈ chainVertices pA as ∧ p ∉ chainVertices pB bs ∧
      q ∈ chainVertices pB bs ∧ q ∉ chainVertices pA as ∧
      SupportsBelow P (chainVertices pA as ∪ chainVertices pB bs) p q ∧
      edgeSlope P f < slope (P.pt p) (P.pt q) ∧ slope (P.pt p) (P.pt q) < edgeSlope P e := by
  obtain ⟨x, hae, hbe, haf, hbf, hMeet⟩ := hCross
  let A := chainVertices pA as
  let B := chainVertices pB bs
  have hNoVertex : ∀ z ∈ A ∪ B, (P.pt z).1 ≠ x := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact chain_edge_no_vertex_inside hA he hae hbe z hz
    · exact chain_edge_no_vertex_inside hB hf haf hbf z hz
  have hEdgeA := chain_edge_vertices hA he
  have hEdgeB := chain_edge_vertices hB hf
  have hStart : e.1 ∈ A ∪ B := Finset.mem_union_left _ hEdgeA.1
  have hStop : f.2 ∈ A ∪ B := Finset.mem_union_right _ hEdgeB.2
  obtain ⟨p, hp, q, hq, hpx, hxq, hSupport, hMin⟩ :=
    exists_lower_support P (A ∪ B) hNoVertex hStart hStop hae hbf
  have hLowA := (hMin _ hStart _ hStop hae hbf).trans_lt (outer_chord_below_crossing hae hbe haf hbf hMeet hAngle)
  have hLowB := hLowA.trans_eq hMeet
  have hSL := height_left (P.pt p) (P.pt q)
  have hSR := height_right (a := P.pt p) (b := P.pt q) (hpx.trans hxq).ne'
  have hEA := chain_edge_supports hA he
  have hEB := chain_edge_supports hB hf
  have hPA (hpA : p ∈ A) : slope (P.pt p) (P.pt q) < edgeSlope P e :=
    slope_contact_left hpx ((hEA p hpA).trans_eq hSL.symm) hLowA
  have hPB (hpB : p ∈ B) : slope (P.pt p) (P.pt q) < edgeSlope P f :=
    slope_contact_left hpx ((hEB p hpB).trans_eq hSL.symm) hLowB
  have hQA (hqA : q ∈ A) : edgeSlope P e < slope (P.pt p) (P.pt q) :=
    slope_contact_right hxq ((hEA q hqA).trans_eq hSR.symm) hLowA
  have hQB (hqB : q ∈ B) : edgeSlope P f < slope (P.pt p) (P.pt q) :=
    slope_contact_right hxq ((hEB q hqB).trans_eq hSR.symm) hLowB
  have hNoB : p ∉ B := by
    intro hpB
    rcases Finset.mem_union.mp hq with hqA | hqB
    · exact lt_asymm (hQA hqA) ((hPB hpB).trans hAngle)
    · exact lt_asymm (hQB hqB) (hPB hpB)
  have hpA := (Finset.mem_union.mp hp).resolve_right hNoB
  have hNoA : q ∉ A := fun hqA => lt_asymm (hPA hpA) (hQA hqA)
  have hqB := (Finset.mem_union.mp hq).resolve_left hNoA
  exact ⟨x, p, q, hpx, hxq, hae, hbe, haf, hbf, hMeet, hpA, hNoB, hqB, hNoA, hSupport, hQB hqB, hPA hpA⟩

end ConvexLean.CrossingBound
