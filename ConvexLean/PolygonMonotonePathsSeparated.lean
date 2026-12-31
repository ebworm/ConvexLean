import ConvexLean.PolygonMonotoneCycleFromPaths
import ConvexLean.PolygonMonotonePathCrossing
import ConvexLean.PolygonMonotoneCertified

/-! Because the boundary winding takes only zero and minus one, the lower
increasing path cannot lie strictly above the upper one at a common column. -/

namespace ConvexLean.PolygonVisibility.MonotoneStatus

open MonotoneTriangulation PolygonWinding
open scoped Topology Classical
noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point}

private theorem off_edges_in_vertical_interval (P : Input n)
    (hX : Function.Injective fun i => (P.pt i).1) (x : ℝ) {a b : ℝ} (h : a < b) :
    ∃ y ∈ Set.Ioo a b, offInputSegments P (x,y) := by
  let bad := (Finset.univ : Finset (Fin n × Fin n)).image fun e => height (P.pt e.1) (P.pt e.2) x
  obtain ⟨y,hy,hAvoid⟩ := (Set.Ioo_infinite h).exists_notMem_finset bad
  refine ⟨y,hy,fun u v hOn => hAvoid (Finset.mem_image.mpr ⟨(u,v),Finset.mem_univ _,?_⟩)⟩
  change height (P.pt u) (P.pt v) x = y
  by_cases hSame : u = v
  · subst v
    rw [segment_same,Set.mem_singleton_iff] at hOn
    have hX := congrArg Prod.fst hOn
    have hY := congrArg Prod.snd hOn
    change x = (P.pt u).1 at hX
    change y = (P.pt u).2 at hY
    rw [hX,height_left,hY]
  · have hNe : (P.pt v).1 ≠ (P.pt u).1 := fun h => hSame (hX h.symm)
    have hCol := segment_collinear hOn
    rw [orient_eq_height hNe,mul_eq_zero] at hCol
    exact (sub_eq_zero.mp (hCol.resolve_left (sub_ne_zero.mpr hNe))).symm

private theorem lower_height_le_upper_at_crossing (P : Input n) (hX : Function.Injective fun i => (P.pt i).1)
    (left right : Fin n) (lower upper : List (Fin n))
    (hSimple : (counterclockwiseLoop left right lower upper).Nodup)
    (hLength : 2 ≤ (counterclockwiseLoop left right lower upper).length)
    (hOriented : (ParentJournal.Trace.ofCycle (counterclockwiseLoop left right lower upper) hSimple hLength).Oriented P)
    (hLower : ((left :: lower) ++ [right]).Pairwise (fun u v => (P.pt u).1 < (P.pt v).1))
    (hUpper : ((left :: upper) ++ [right]).Pairwise (fun u v => (P.pt u).1 < (P.pt v).1))
    {a b c d : Fin n} {preL postL preU postU : List (Fin n)}
    (hLSplit : (left :: lower) ++ [right] = preL ++ a :: b :: postL)
    (hUSplit : (left :: upper) ++ [right] = preU ++ c :: d :: postU)
    {x : ℝ} (ha : (P.pt a).1 ≤ x) (hb : x < (P.pt b).1) (hc : (P.pt c).1 ≤ x) (hd : x < (P.pt d).1) :
    height (P.pt a) (P.pt b) x ≤ height (P.pt c) (P.pt d) x := by
  by_contra! hWrong
  obtain ⟨y,hy,hOff⟩ := off_edges_in_vertical_interval P hX x hWrong
  let z : Point := (x,y)
  let K := ParentJournal.Trace.ofCycle (counterclockwiseLoop left right lower upper) hSimple hLength
  let w : EdgeWeight n := fun u v => edgeWeight (P.pt u) (P.pt v) z
  have hL := pathWeight_of_crossing P z hLSplit ha hb hLower
  have hU := pathWeight_of_crossing P z hUSplit hc hd hUpper
  have hCycle : K.winding P z = pathWeight w left (lower ++ [right])-pathWeight w left (upper ++ [right]) :=
    counterclockwiseLoop_winding P left right lower upper hSimple hLength hX z
  change pathWeight w left (lower ++ [right]) = _ at hL
  change pathWeight w left (upper ++ [right]) = _ at hU
  have hBelow : z.2 < height (P.pt a) (P.pt b) z.1 := hy.2
  have hAbove : ¬ z.2 < height (P.pt c) (P.pt d) z.1 := hy.1.not_gt
  rw [hL,hU,ite_eq_left hBelow,ite_eq_right hAbove,sub_zero] at hCycle
  have hKOff : z ∉ K.support P := fun ⟨e,_,hz⟩ => hOff e.1 e.2 hz
  rcases K.winding_eq_neg_one_or_zero hX hOriented hKOff with hW | hW <;> omega

private theorem successor_split {left right v : Fin n} {chain : List (Fin n)}
    (h : v ∈ chain) (hSorted : ((left :: chain) ++ [right]).Pairwise (fun a b => (P.pt a).1 < (P.pt b).1)) :
    ∃ w before after, (left :: chain) ++ [right] = before ++ v :: w :: after ∧ (P.pt v).1 < (P.pt w).1 := by
  obtain ⟨pre,post,hSplit⟩ := List.mem_iff_append.mp h
  obtain ⟨w,after,hRest⟩ := List.exists_cons_of_ne_nil (show post ++ [right] ≠ [] by simp)
  have hEq : (left :: chain) ++ [right] = (left :: pre) ++ v :: w :: after := by
    rw [hSplit]
    simpa only [List.cons_append,List.append_assoc] using congrArg (fun xs => left :: (pre ++ v :: xs)) hRest
  refine ⟨w,left :: pre,after,hEq,?_⟩
  rw [hEq] at hSorted
  exact (List.pairwise_cons.mp (List.pairwise_append.mp hSorted).2.1).1 w List.mem_cons_self

private theorem no_height_equality_between_distinct_vertices (P : Input n) (hGP : Projection.GeneralPosition P)
    {a b v : Fin n} (ha : (P.pt a).1 < (P.pt v).1) (hb : (P.pt v).1 < (P.pt b).1) :
    height (P.pt a) (P.pt b) (P.pt v).1 ≠ (P.pt v).2 := by
  intro he
  have hab : a ≠ b := fun h => (ha.trans hb).ne (congrArg (fun i => (P.pt i).1) h)
  have hav : a ≠ v := fun h => ha.ne (congrArg (fun i => (P.pt i).1) h)
  have hbv : b ≠ v := fun h => hb.ne (congrArg (fun i => (P.pt i).1) h).symm
  apply hGP a b v hab hav hbv
  rw [orient_eq_height (ha.trans hb).ne',he,sub_self,mul_zero]

theorem chainSeparated_of_oriented_paths (P : Input n) (hGP : Projection.GeneralPosition P)
    (hX : Function.Injective fun i => (P.pt i).1) {left right : Fin n} {lower upper : List (Fin n)}
    (hLower : ((left :: lower) ++ [right]).Pairwise (fun u v => (P.pt u).1 < (P.pt v).1))
    (hUpper : ((left :: upper) ++ [right]).Pairwise (fun u v => (P.pt u).1 < (P.pt v).1))
    (hSimple : (counterclockwiseLoop left right lower upper).Nodup)
    (hLength : 2 ≤ (counterclockwiseLoop left right lower upper).length)
    (hOriented : (ParentJournal.Trace.ofCycle (counterclockwiseLoop left right lower upper) hSimple hLength).Oriented P) :
    chainSeparated P left right lower upper := by
  intro side a b pre after hSplit v hv ha hb
  have hNo := no_height_equality_between_distinct_vertices P hGP ha hb
  have hDx : 0 < (P.pt b).1-(P.pt a).1 := sub_pos.mpr (ha.trans hb)
  cases side
  · have hV : v ∈ upper := hv
    obtain ⟨w,preU,postU,hUSplit,hw⟩ := successor_split hV hUpper
    have hBound := lower_height_le_upper_at_crossing P hX left right lower upper hSimple hLength hOriented
      hLower hUpper hSplit hUSplit ha.le hb le_rfl hw
    simp only [abscissa,height_left] at hBound
    have hLt := lt_of_le_of_ne hBound hNo
    change orient (P.pt a) (P.pt v) (P.pt b) < 0
    rw [orient_swap_last,orient_eq_height (sub_ne_zero.mp hDx.ne')]
    exact neg_neg_of_pos (mul_pos hDx (sub_pos.mpr hLt))
  · have hV : v ∈ lower := hv
    obtain ⟨w,preL,postL,hLSplit,hw⟩ := successor_split hV hLower
    have hBound := lower_height_le_upper_at_crossing P hX left right lower upper hSimple hLength hOriented
      hLower hUpper hLSplit hSplit le_rfl hw ha.le hb
    simp only [abscissa,height_left] at hBound
    have hLt := lt_of_le_of_ne hBound hNo.symm
    change 0 < orient (P.pt a) (P.pt v) (P.pt b)
    rw [orient_swap_last,orient_eq_height (sub_ne_zero.mp hDx.ne')]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hDx (sub_neg.mpr hLt))

end

end ConvexLean.PolygonVisibility.MonotoneStatus
