import ConvexLean.AreaSupport
import ConvexLean.PilotCount

/-! Projected exposed upper-hull edges form a noncrossing graph. The same
argument applies to lower edges after reflecting the lifted heights. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open scoped Classical

def UpperHullEdge (S : Set Lift) (a b : Lift) : Prop :=
  ∃ q : Point, ∀ w ∈ S, value q w ≤ value q a ∧ (value q w = value q a ↔ w = a ∨ w = b)

private theorem value_mixture (q : Point) (a b : Lift) (s t : ℝ) :
    value q (s • a + t • b) = s * value q a + t * value q b := by
  simp only [← objective_apply, map_add, map_smul, smul_eq_mul]

private theorem both_eq_of_weighted_max {f g cap s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hSum : s + t = 1) (hf : f ≤ cap) (hg : g ≤ cap) (hEq : s * f + t * g = cap) : f = cap ∧ g = cap := by
  have hZero : s * (cap - f) + t * (cap - g) = 0 := by linear_combination cap * hSum - hEq
  have hLeft := mul_nonneg hs.le (sub_nonneg.mpr hf)
  have hRight := mul_nonneg ht.le (sub_nonneg.mpr hg)
  have hL : s * (cap - f) = 0 := by linarith
  have hR : t * (cap - g) = 0 := by linarith
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left hs.ne')).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp hR).resolve_left ht.ne')).symm⟩

theorem upperHullEdge_openSegment_disjoint {S : Set Lift} {u v a b : Lift}
    (hu : u ∈ S) (hv : v ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hUV : UpperHullEdge S u v) (hAB : UpperHullEdge S a b)
    (hDistinct : ({u, v} : Set Lift) ≠ {a, b}) :
    Disjoint (openSegment ℝ u.1 v.1) (openSegment ℝ a.1 b.1) := by
  rw [Set.disjoint_left]
  rintro point ⟨s, t, hs, ht, hSum, hPoint⟩ ⟨p, q, hp, hq, hSum', hPoint'⟩
  obtain ⟨du, hAbove⟩ := hUV
  obtain ⟨da, hBelow⟩ := hAB
  let x := s • u + t • v
  let y := p • a + q • b
  have hXY : x.1 = y.1 := hPoint.trans hPoint'.symm
  have hX : value du x = value du u := by
    change value du (s • u + t • v) = value du u
    rw [value_mixture, (hAbove v hv).2.mpr (Or.inr rfl), ← add_mul, hSum, one_mul]
  have hY : value da y = value da a := by
    change value da (p • a + q • b) = value da a
    rw [value_mixture, (hBelow b hb).2.mpr (Or.inr rfl), ← add_mul, hSum', one_mul]
  have hUp : value du y ≤ value du u := by
    rw [show y = p • a + q • b from rfl, value_mixture]
    calc
      _ ≤ p * value du u + q * value du u :=
        add_le_add (mul_le_mul_of_nonneg_left (hAbove a ha).1 hp.le)
          (mul_le_mul_of_nonneg_left (hAbove b hb).1 hq.le)
      _ = _ := by rw [← add_mul, hSum', one_mul]
  have hDown : value da x ≤ value da a := by
    rw [show x = s • u + t • v from rfl, value_mixture]
    calc
      _ ≤ s * value da a + t * value da a :=
        add_le_add (mul_le_mul_of_nonneg_left (hBelow u hu).1 hs.le)
          (mul_le_mul_of_nonneg_left (hBelow v hv).1 ht.le)
      _ = _ := by rw [← add_mul, hSum, one_mul]
  have hDiff (dir : Point) : value dir y - value dir x = y.2 - x.2 := by
    unfold value
    rw [hXY]
    ring
  have hSame : value du y = value du u := by
    linarith only [hDiff du, hDiff da, hUp, hDown, hX, hY]
  have hWeighted : p * value du a + q * value du b = value du u := by
    rw [show y = p • a + q • b from rfl, value_mixture] at hSame
    exact hSame
  obtain ⟨hVa, hVb⟩ := both_eq_of_weighted_max hp hq hSum' (hAbove a ha).1 (hAbove b hb).1 hWeighted
  rcases (hAbove a ha).2.mp hVa with rfl | rfl <;> rcases (hAbove b hb).2.mp hVb with rfl | rfl
  · exact hab rfl
  · exact hDistinct rfl
  · exact hDistinct (by ext z; simp [or_comm])
  · exact hab rfl

private theorem curve_openSegment {a b : Point} {x : ℝ} (hl : a.1 < x) (hr : x < b.1) :
    (x, height a b x) ∈ openSegment ℝ a b := by
  have hWidth : 0 < b.1 - a.1 := sub_pos.mpr (hl.trans hr)
  let s := (x - a.1) / (b.1 - a.1)
  have hPos : 0 < s := div_pos (sub_pos.mpr hl) hWidth
  have hBelow : s < 1 := (div_lt_one hWidth).mpr (by linarith)
  have hFact : s * (b.1 - a.1) = x - a.1 := div_mul_cancel₀ _ hWidth.ne'
  have hx : (1 - s) * a.1 + s * b.1 = x := by linear_combination hFact
  refine ⟨1 - s, s, sub_pos.mpr hBelow, hPos, by ring, Prod.ext hx ?_⟩
  change (1 - s) * a.2 + s * b.2 = height a b x
  rw [← hx, height_affine _ _ _ _ _ _ (by ring : 1 - s + s = 1), height_left,
    height_right (sub_ne_zero.mp hWidth.ne')]

theorem upperHullEdge_card_le {n : Nat} (lift : Fin n → Lift)
    (hX : Function.Injective fun i => (lift i).1.1) (edges : Finset (Fin n × Fin n))
    (hRight : ∀ e ∈ edges, (lift e.1).1.1 < (lift e.2).1.1)
    (hEdge : ∀ e ∈ edges, UpperHullEdge (Set.range lift) (lift e.1) (lift e.2)) : edges.card ≤ 3 * n := by
  let P : Input n := ⟨fun i => (lift i).1, fun _ _ h => hX (congrArg Prod.fst h)⟩
  have hLift : Function.Injective lift := fun _ _ h => hX (congrArg (fun z : Lift => z.1.1) h)
  apply Pilot.edge_card_le_three_mul P edges hX hRight
  intro e he f hf hNe x heL heR hfL hfR heq
  have hPairs : ({lift e.1, lift e.2} : Set Lift) ≠ {lift f.1, lift f.2} := by
    intro h
    have hL : lift e.1 ∈ ({lift f.1, lift f.2} : Set Lift) := by rw [← h]; simp
    have hR : lift e.2 ∈ ({lift f.1, lift f.2} : Set Lift) := by rw [← h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL hR
    rcases hL with hL | hL <;> rcases hR with hR | hR
    · have hIdx := hLift (hL.trans hR.symm)
      exact (ne_of_lt (hRight e he)) (congrArg (fun i => (lift i).1.1) hIdx)
    · exact hNe (Prod.ext (hLift hL) (hLift hR))
    · have hOrder := hRight f hf
      rw [← hLift hR, ← hLift hL] at hOrder
      exact (hRight e he).asymm hOrder
    · have hIdx := hLift (hL.trans hR.symm)
      exact (ne_of_lt (hRight e he)) (congrArg (fun i => (lift i).1.1) hIdx)
  have hfNe : lift f.1 ≠ lift f.2 := fun h => (hRight f hf).ne (congrArg (fun z : Lift => z.1.1) h)
  have hDis := upperHullEdge_openSegment_disjoint (S := Set.range lift)
    (u := lift e.1) (v := lift e.2) (a := lift f.1) (b := lift f.2) ⟨e.1, rfl⟩ ⟨e.2, rfl⟩ ⟨f.1, rfl⟩ ⟨f.2, rfl⟩
    hfNe (hEdge e he) (hEdge f hf) hPairs
  have heSeg := curve_openSegment heL heR
  have hfSeg := curve_openSegment hfL hfR
  rw [← heq] at hfSeg
  exact Set.disjoint_left.mp hDis heSeg hfSeg

def reflectLift (w : Lift) : Lift := (w.1, -w.2)

theorem hullEdge_card_le_of_upper_or_lower {n : Nat} (lift : Fin n → Lift)
    (hX : Function.Injective fun i => (lift i).1.1) (edges : Finset (Fin n × Fin n))
    (hRight : ∀ e ∈ edges, (lift e.1).1.1 < (lift e.2).1.1)
    (hSide : ∀ e ∈ edges, UpperHullEdge (Set.range lift) (lift e.1) (lift e.2) ∨
      UpperHullEdge (Set.range (reflectLift ∘ lift)) (reflectLift (lift e.1)) (reflectLift (lift e.2))) :
    edges.card ≤ 6 * n := by
  let top := edges.filter fun e => UpperHullEdge (Set.range lift) (lift e.1) (lift e.2)
  let bottom := edges.filter fun e => ¬ UpperHullEdge (Set.range lift) (lift e.1) (lift e.2)
  have hTop : top.card ≤ 3 * n := upperHullEdge_card_le lift hX top
    (fun e he => hRight e (Finset.mem_filter.mp he).1) (fun e he => (Finset.mem_filter.mp he).2)
  have hBottom : bottom.card ≤ 3 * n := upperHullEdge_card_le (reflectLift ∘ lift) hX bottom
    (fun e he => hRight e (Finset.mem_filter.mp he).1) (fun e he => by
      obtain ⟨he, hNot⟩ := Finset.mem_filter.mp he
      exact (hSide e he).resolve_left hNot)
  have hUnion : edges = top ∪ bottom := by
    ext e
    simp only [top, bottom, Finset.mem_union, Finset.mem_filter]
    tauto
  calc
    edges.card = (top ∪ bottom).card := congrArg Finset.card hUnion
    _ ≤ top.card + bottom.card := Finset.card_union_le _ _
    _ ≤ 6 * n := by omega

end ConvexLean.AreaEnvelope
