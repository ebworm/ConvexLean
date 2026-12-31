import ConvexLean.PolygonMonotoneCycleWeight

/-! An increasing chain contributes exactly its single upward crossing at
a queried column, including a column through one of its vertices. -/

namespace ConvexLean.PolygonVisibility.MonotoneTriangulation

open PolygonWinding
noncomputable section

variable {n : ℕ}

private theorem edgeWeight_same_side {a b z : Point} (h : (a.1 ≤ z.1 ↔ b.1 ≤ z.1)) :
    edgeWeight a b z = 0 := by
  change (if z.2 < height a b z.1 then
    (if a.1 ≤ z.1 then (1 : ℤ) else 0) - (if b.1 ≤ z.1 then 1 else 0) else 0) = 0
  simp [h]

private theorem edgeWeight_crosses_rightward {a b z : Point} (ha : a.1 ≤ z.1) (hb : z.1 < b.1) :
    edgeWeight a b z = if z.2 < height a b z.1 then 1 else 0 := by
  change (if z.2 < height a b z.1 then
    (if a.1 ≤ z.1 then (1 : ℤ) else 0) - (if b.1 ≤ z.1 then 1 else 0) else 0) = _
  simp [ha,hb.not_ge]

private def wholePathWeight (w : EdgeWeight n) : List (Fin n) → ℤ
  | [] => 0
  | a :: xs => pathWeight w a xs

private theorem wholePathWeight_zero_of_same_side (P : Input n) (z : Point) (xs : List (Fin n))
    (h : ∀ u ∈ xs, z.1 < (P.pt u).1) :
    wholePathWeight (fun a b => edgeWeight (P.pt a) (P.pt b) z) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      have ha := h a List.mem_cons_self
      have hb := h b (by simp)
      change edgeWeight (P.pt a) (P.pt b) z + wholePathWeight _ (b :: xs) = 0
      rw [edgeWeight_same_side (by simp [ha.not_ge,hb.not_ge]),ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),add_zero]

private theorem wholePathWeight_crossing (P : Input n) (z : Point) (a b : Fin n)
    (pre after : List (Fin n)) (ha : (P.pt a).1 ≤ z.1) (hb : z.1 < (P.pt b).1)
    (hSorted : (pre ++ a :: b :: after).Pairwise (fun u v => (P.pt u).1 < (P.pt v).1)) :
    wholePathWeight (fun u v => edgeWeight (P.pt u) (P.pt v) z) (pre ++ a :: b :: after) =
      if z.2 < height (P.pt a) (P.pt b) z.1 then 1 else 0 := by
  induction pre with
  | nil =>
    have hTail := (List.pairwise_cons.mp hSorted).2
    have hAll (v : Fin n) (hv : v ∈ b :: after) : z.1 < (P.pt v).1 := by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hb
      · exact hb.trans ((List.pairwise_cons.mp hTail).1 v hv)
    change edgeWeight (P.pt a) (P.pt b) z + wholePathWeight _ (b :: after) = _
    rw [wholePathWeight_zero_of_same_side P z _ hAll,add_zero,edgeWeight_crosses_rightward ha hb]
  | cons u pre ih =>
    have hHead := (List.pairwise_cons.mp hSorted).1
    have hTail := (List.pairwise_cons.mp hSorted).2
    have hu : (P.pt u).1 ≤ z.1 := (hHead a (by simp)).le.trans ha
    have hRest := ih hTail
    cases pre with
    | nil =>
      simp only [List.singleton_append]
      change edgeWeight (P.pt u) (P.pt a) z +
        wholePathWeight (fun i j => edgeWeight (P.pt i) (P.pt j) z) (a :: b :: after) = _
      rw [edgeWeight_same_side (by simp [hu,ha]),zero_add]
      exact hRest
    | cons v pre =>
      have hv : (P.pt v).1 ≤ z.1 := ((List.pairwise_cons.mp hTail).1 a (by simp)).le.trans ha
      change edgeWeight (P.pt u) (P.pt v) z +
        wholePathWeight (fun i j => edgeWeight (P.pt i) (P.pt j) z) (v :: (pre ++ a :: b :: after)) = _
      rw [edgeWeight_same_side (by simp [hu,hv]),zero_add]
      exact hRest

theorem pathWeight_of_crossing (P : Input n) (z : Point) {start a b : Fin n}
    {tail pre after : List (Fin n)} (hSplit : start :: tail = pre ++ a :: b :: after)
    (ha : (P.pt a).1 ≤ z.1) (hb : z.1 < (P.pt b).1)
    (hSorted : (start :: tail).Pairwise (fun u v => (P.pt u).1 < (P.pt v).1)) :
    pathWeight (fun u v => edgeWeight (P.pt u) (P.pt v) z) start tail =
      if z.2 < height (P.pt a) (P.pt b) z.1 then 1 else 0 := by
  change wholePathWeight _ (start :: tail) = _
  rw [hSplit]
  exact wholePathWeight_crossing P z a b pre after ha hb (hSplit ▸ hSorted)

end

end ConvexLean.PolygonVisibility.MonotoneTriangulation
