import ConvexLean.AreaUpperHullOutput
import ConvexLean.AreaBoundaryFaceLabel

/-! The measured upper hull starts with exact singleton and two-site
rows. Their optimizer boundaries have an unbounded ordinate interval. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

theorem pairBridge_order (a b : Lift) (hX : a.1.1 < b.1.1) (x y : ℝ) :
    (value (x, y) b ≤ value (x, y) a ↔ x ≤ (bridgeLine a b).eval y) ∧
      (value (x, y) a ≤ value (x, y) b ↔ (bridgeLine a b).eval y ≤ x) := by
  let edge := (bridgeLine a b).eval y
  have ht := bridgeLine_tie a b hX.ne y
  have hGap : value (x, y) b - value (x, y) a = (b.1.1 - a.1.1) * (x - edge) := by
    simp only [value] at ht ⊢
    change b.2 + b.1.1 * x + b.1.2 * y - (a.2 + a.1.1 * x + a.1.2 * y) =
      (b.1.1 - a.1.1) * (x - edge)
    linear_combination -ht
  have hv : 0 < b.1.1 - a.1.1 := sub_pos.mpr hX
  constructor
  · rw [← sub_nonpos, hGap]
    exact ⟨fun h => sub_nonpos.mp (nonpos_of_mul_nonpos_right h hv),
      fun h => mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr h)⟩
  · rw [← sub_nonneg, hGap]
    exact ⟨fun h => sub_nonneg.mp (nonneg_of_mul_nonneg_right h hv),
      fun h => mul_nonneg hv.le (sub_nonneg.mpr h)⟩

def pairBoundaryPieces (a b : Lift) : BoundaryPiece Bool × BoundaryPiece Bool :=
  (⟨none, none, some ⟨bridgeLine a b, true⟩⟩, ⟨none, some ⟨bridgeLine a b, false⟩, none⟩)

theorem pairBoundaryPieces_correct (a b : Lift) (hX : a.1.1 < b.1.1) (y : ℝ) :
    let lift := fun side : Bool => if side then b else a
    BoundarySlice lift ({a, b} : Set Lift) false (pairBoundaryPieces a b).1 y ∧
      BoundarySlice lift ({a, b} : Set Lift) true (pairBoundaryPieces a b).2 y := by
  constructor
  · refine ⟨fun x => ?_, ?_, ?_⟩
    · simpa [pairBoundaryPieces, BoundaryPiece.allows, WithinEnd, BoundaryPiece.westAllows,
        BoundaryPiece.eastAllows, Set.forall_mem_insert] using (pairBridge_order a b hX x y).1.symm
    · simp [pairBoundaryPieces]
    · intro bound hBound
      have he : (⟨bridgeLine a b, true⟩ : BoundaryLimit Bool) = bound := Option.some.inj hBound
      subst bound
      simp [bridgeLine_tie a b hX.ne y]
  · refine ⟨fun x => ?_, ?_, ?_⟩
    · simpa [pairBoundaryPieces, BoundaryPiece.allows, WithinEnd, BoundaryPiece.westAllows,
        BoundaryPiece.eastAllows, Set.forall_mem_insert] using (pairBridge_order a b hX x y).2.symm
    · intro bound hBound
      have he : (⟨bridgeLine a b, false⟩ : BoundaryLimit Bool) = bound := Option.some.inj hBound
      subst bound
      simp [bridgeLine_tie a b hX.ne y]
    · simp [pairBoundaryPieces]

end ConvexLean.AreaEnvelope

namespace ConvexLean.AreaBuckets

open AreaEnvelope (Lift UpperHullEdge value bridgeLine bridgeLine_tie pairBridge_order)
open Cost (Counted)

def prepareUpperSingleton (site : Write) : Counted (UpperHullOutput [site]) :=
  ⟨{ rows := [⟨site, (0, 0), []⟩]
     fromInput := by intro row hr; have h := List.mem_singleton.mp hr; simp [h]
     strict := by
       intro row hr w hw hNe
       have h := List.mem_singleton.mp hr
       obtain ⟨v, hv, rfl⟩ := hw
       have he := List.mem_singleton.mp hv
       exact (hNe (by rw [h, he])).elim
     completeSites := by
       intro z hz _
       obtain ⟨v, hv, rfl⟩ := hz
       have he := List.mem_singleton.mp hv
       exact ⟨⟨site, (0, 0), []⟩, by simp, congrArg Write.lift he.symm⟩
     distinctRows := by simp
     neighborsNodup := by intro row hr; simp [List.mem_singleton.mp hr]
     neighborsExact := by
       intro row hr z
       rw [List.mem_singleton.mp hr]
       simp only [List.not_mem_nil, false_iff]
       rintro ⟨⟨v, hv, rfl⟩, hn, _⟩
       exact hn (congrArg Write.lift (List.mem_singleton.mp hv)) }, 20⟩

private theorem liftedSites_pair (left right : Write) : liftedSites [left, right] = {left.lift, right.lift} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases List.mem_cons.mp hw with he | he
    · simp [he]
    · simp [List.mem_singleton.mp he]
  · intro hz
    rcases Set.mem_insert_iff.mp hz with he | he
    · exact ⟨left, by simp, he.symm⟩
    · exact ⟨right, by simp, (Set.mem_singleton_iff.mp he).symm⟩

def prepareUpperPair (left right : Write) (hX : left.lift.1.1 < right.lift.1.1) :
    Counted (UpperHullOutput [left, right]) := by
  let x := (bridgeLine left.lift right.lift).eval 0
  let a : UpperWriteRow := ⟨left, (x - 1, 0), [right.lift]⟩
  let b : UpperWriteRow := ⟨right, (x + 1, 0), [left.lift]⟩
  have hTie := bridgeLine_tie left.lift right.lift hX.ne 0
  have hNe : left.lift ≠ right.lift := fun h => hX.ne (congrArg (fun w : Lift => w.1.1) h)
  have hEdgeL : UpperHullEdge (liftedSites [left, right]) left.lift right.lift := by
    refine ⟨(x, 0), fun w hw => ?_⟩
    rw [liftedSites_pair] at hw
    rcases Set.mem_insert_iff.mp hw with he | he
    · rw [he]
      simp
    · rw [Set.mem_singleton_iff.mp he]
      simp [← hTie, x]
  have hEdgeR : UpperHullEdge (liftedSites [left, right]) right.lift left.lift := by
    refine ⟨(x, 0), fun w hw => ?_⟩
    rw [liftedSites_pair] at hw
    rcases Set.mem_insert_iff.mp hw with he | he
    · rw [he]
      simp [hTie, x]
    · rw [Set.mem_singleton_iff.mp he]
      simp
  refine ⟨⟨[a, b], ?_, ?_, ?_, ?_, ?_, ?_⟩, 52⟩
  · intro row hr
    rcases List.mem_cons.mp hr with he | he
    · simp [he, a]
    · simp [List.mem_singleton.mp he, b]
  · intro row hr v hv hNeSite
    rw [liftedSites_pair] at hv
    rcases List.mem_cons.mp hr with he | he
    · subst row
      have hv' := Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hv).resolve_left hNeSite)
      rw [hv']
      exact lt_of_not_ge (fun h => (by linarith : ¬ x ≤ x - 1)
        ((pairBridge_order left.lift right.lift hX (x - 1) 0).2.mp h))
    · have he' := List.mem_singleton.mp he
      subst row
      have hv' := (Set.mem_insert_iff.mp hv).resolve_right (fun h => hNeSite (Set.mem_singleton_iff.mp h))
      rw [hv']
      exact lt_of_not_ge (fun h => (by linarith : ¬ x + 1 ≤ x)
        ((pairBridge_order left.lift right.lift hX (x + 1) 0).1.mp h))
  · intro z hz _
    rw [liftedSites_pair] at hz
    rcases Set.mem_insert_iff.mp hz with he | he
    · exact ⟨a, by simp, he.symm⟩
    · exact ⟨b, by simp, (Set.mem_singleton_iff.mp he).symm⟩
  · have hProj : left.lift.1 ≠ right.lift.1 := fun h => hX.ne (congrArg Prod.fst h)
    simp [List.pairwise_cons, a, b, hProj]
  · intro row hr
    rcases List.mem_cons.mp hr with he | he
    · simp [he, a]
    · simp [List.mem_singleton.mp he, b]
  · intro row hr z
    rw [liftedSites_pair]
    rcases List.mem_cons.mp hr with he | he
    · rw [he]
      constructor
      · intro hz
        rw [List.mem_singleton.mp hz]
        exact ⟨by simp, Ne.symm hNe, by rwa [← liftedSites_pair]⟩
      · rintro ⟨hz, hn, _⟩
        exact List.mem_singleton.mpr (Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hz).resolve_left hn))
    · rw [List.mem_singleton.mp he]
      constructor
      · intro hz
        rw [List.mem_singleton.mp hz]
        exact ⟨by simp, hNe, by rwa [← liftedSites_pair]⟩
      · rintro ⟨hz, hn, _⟩
        exact List.mem_singleton.mpr ((Set.mem_insert_iff.mp hz).resolve_right (fun h => hn (Set.mem_singleton_iff.mp h)))

end ConvexLean.AreaBuckets
