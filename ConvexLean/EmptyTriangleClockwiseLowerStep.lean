import ConvexLean.EmptyTriangleClockwiseOrderFinish
import ConvexLean.EmptyTriangleClockwiseMirror

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines State bayStop)
open EmptyTriangleDualBayGeometry (Frontier)

variable {n : Nat} {P : Input n}

def reverseOrder (order : Array (Fin n)) : Array (Fin n) := order.toList.reverse.toArray

theorem reverseOrder_at (order : Array (Fin n)) (j : Nat) (hj : j < order.size) :
    (reverseOrder order)[j]? = order[order.size-1-j]? := by
  have hJ : j < order.toList.reverse.length := by simpa
  have hK : order.size-1-j < order.size := by omega
  unfold reverseOrder
  rw [List.getElem?_toArray,List.getElem?_eq_getElem hJ,List.getElem_reverse,Array.getElem?_eq_getElem hK]
  simp

theorem mirror_aligned {F : Frontier P} {order : Array (Fin n)} (h : F.Aligned order) :
    (mirror F).Aligned (reverseOrder order) := by
  refine ⟨by simpa [reverseOrder] using h.size,?_⟩
  intro a
  have hPos := (mirror F).positionBound a
  have ha : (mirror F).position a < order.size := h.size.symm ▸ hPos
  rw [reverseOrder_at order _ ha,h.size]
  change order[n-1-(n-1-F.position a)]? = some a
  have hA := F.positionBound a
  rw [show n-1-(n-1-F.position a) = F.position a by omega]
  exact h.read a

theorem Model.lower_step {t : Index n} {s : State n} {F : Frontier P}
    (m : Model (antipodal P) t s.order.toList.reverse s.lower) (hAligned : F.Aligned s.order)
    (hParents : F.lowerParentModel s.lower) (hChron : F.chronological) (hGP : Projection.GeneralPosition P)
    (L : Lines n) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {a b : Fin n} {i : Nat} (ha : s.order[i]? = some a) (hb : s.order[i+1]? = some b) (hr : F.Ready a b) :
    ∃ (next : Index n) (stop : Option (Fin n))
      (model : Model (antipodal P) next ((s.order.setIfInBounds i b).setIfInBounds (i+1) a).toList.reverse
        (EmptyTriangleDualSweep.setAt s.lower b stop)),
      (update (reverseLines L) t b a).out = some (next,stop) ∧
      stop = (bayStop L false s.lower b (n+1) (if i = 0 then none else s.order[i-1]?)).out ∧
      (update (reverseLines L) t b a).steps+24*(model.shape.weightTree (mirror (F.exchange a b)).position).weight ≤
        24*(m.shape.weightTree (mirror F).position).weight+112 := by
  let mirrored : State n := {s with order := reverseOrder s.order, upper := s.lower}
  let j := (mirror F).position b
  let U := reverseLines L
  have hAlign := mirror_aligned hAligned
  have hReadB : mirrored.order[j]? = some b := hAlign.read b
  have hReady := mirror_ready F hr
  have hReadA : mirrored.order[j+1]? = some a := by
    have hh := hAlign.read a
    rwa [hReady.adjacent] at hh
  have hNd := aligned_order_nodup hAlign
  have hModel : Model (antipodal P) t mirrored.order.toList mirrored.upper := by
    simpa [mirrored,reverseOrder] using m
  have hReSlope (i j : Fin n) : U.slope i < U.slope j ↔ ((antipodal P).pt i).1 < ((antipodal P).pt j).1 := by
    change -L.slope i < -L.slope j ↔ -(P.pt i).1 < -(P.pt j).1
    rw [neg_lt_neg_iff,neg_lt_neg_iff,hSlope]
  have hReTurn : ∀ a b c, U.leftTurn a b c = true ↔ 0 < orient ((antipodal P).pt a) ((antipodal P).pt b) ((antipodal P).pt c) := by
    simpa [U,reverseLines] using hTurn
  have hReGP : Projection.GeneralPosition (antipodal P) := by
    intro a b c ha hb hc
    simpa using hGP a b c ha hb hc
  obtain ⟨r,hit,shift,hOut,hStop,hCharge⟩ := hModel.upper_step hAlign ((mirror_parent_model F s.lower).mpr hParents)
    (mirror_chronological F hChron) hReGP U hReSlope hReTurn hReadB hReady hNd
  have hNewModel := shift.after_swap_model hModel hNd hReadB hReadA
  have hSize : s.order.size = n := hAligned.size
  have hPosB := (hAligned.read_iff (i+1) b).mp hb
  have hBound := F.positionBound b
  have hJ : j = n-1-(i+1) := by change n-1-F.position b = _; rw [hPosB]
  have hNext : mirrored.order[j+2]? = if i = 0 then none else s.order[i-1]? := by
    by_cases hi : i = 0
    · have he : j+2 = mirrored.order.size := by
        change j+2 = (reverseOrder s.order).size
        simp [reverseOrder,hSize]
        omega
      rw [ite_eq_left hi,he]
      exact Array.getElem?_eq_none (Nat.le_refl _)
    · have hJBound : j+2 < s.order.size := by omega
      change (reverseOrder s.order)[j+2]? = _
      rw [reverseOrder_at _ _ hJBound,ite_eq_right hi]
      have he : s.order.size-1-(j+2) = i-1 := by omega
      rw [he]
  have hReverseSwap : ((mirrored.order.setIfInBounds j a).setIfInBounds (j+1) b).toList =
      ((s.order.setIfInBounds i b).setIfInBounds (i+1) a).toList.reverse := by
    rw [swap_array_view hReadB hReadA hNd,swap_array_view ha hb (aligned_order_nodup hAligned),Equiv.swap_comm b a]
    simp [mirrored,reverseOrder,List.map_reverse]
  rw [hReverseSwap] at hNewModel
  obtain ⟨model⟩ := hNewModel
  have hOldShape := hModel.indexed.shape_unique m.indexed
  have hNewShape := model.indexed.shape_unique shift.indexed
  refine ⟨_,hit.stop,model,hOut,?_,?_⟩
  · rw [hNext] at hStop
    simpa only [U,reverse_bayStop] using hStop
  · simpa only [U,mirror_exchange,hNewShape,← hOldShape] using hCharge

end ConvexLean.EmptyTriangleClockwiseIndex
