import ConvexLean.EmptyTriangleClockwiseCharge
import ConvexLean.EmptyTriangleClockwiseLeafOrder

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines State bayStop)
open EmptyTriangleDualBayGeometry (Frontier crossing bayStop_upper_correct)

variable {n : Nat} {P : Input n}

theorem Model.upper_step {t : Index n} {s : State n} {F : Frontier P}
    (m : Model P t s.order.toList s.upper) (hAligned : F.Aligned s.order) (hParents : F.upperParentModel s.upper)
    (hChron : F.chronological) (hGP : Projection.GeneralPosition P)
    (L : Lines n) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {a b : Fin n} {i : Nat} (ha : s.order[i]? = some a) (hr : F.Ready a b) (hUnique : s.order.toList.Nodup) :
    ∃ r : ReadyBranches m.shape a b, ∃ (hit : Hit n) (shift : Shifted P t m.shape r hit),
      (update L t a b).out = some ((t.removeReady a b).insert hit.edge a hit.stop,hit.stop) ∧
      hit.stop = (bayStop L true s.upper a (n+1) s.order[i+2]?).out ∧
      (update L t a b).steps+24*(shift.next.weightTree (F.exchange a b).position).weight ≤
        24*(m.shape.weightTree F.position).weight+112 := by
  have haMem : a ∈ s.order.toList := List.mem_of_getElem? (by simpa using ha)
  obtain ⟨r⟩ := m.ready_branches hr haMem hParents
  obtain ⟨p⟩ := m.prune_ready r hUnique
  obtain ⟨pre,post,hBefore,hAfter⟩ := p.leaves
  have hLeaves : s.order.toList.map some++[none] = pre++[some a,some b]++r.lower.leaves++post :=
    m.leaves.symm.trans hBefore
  have hPreRead : s.order[pre.length]? = some a := by
    simpa using (cut_after_ready s.order.toList pre r.lower.leaves post a b hLeaves).1
  have hi : F.position a = i := (hAligned.read_iff i a).mp ha
  have hPreLen : pre.length = i := ((hAligned.read_iff pre.length a).mp hPreRead).symm.trans hi
  have hFirst : r.lower.first = s.order[i+2]? := by
    simpa [hPreLen] using after_ready_first s.order.toList pre post r.lower a b hLeaves
  have hAhead (j : Fin n) (hj : some j ∈ r.lower.leaves) : F.ahead a j := by
    obtain ⟨k,hk,hRead⟩ := after_ready_member s.order.toList pre post r.lower a b j hLeaves hj
    have hj' := (hAligned.read_iff k j).mp (by simpa using hRead)
    change F.position a < F.position j
    omega
  let cut := t.removeReady a b
  have hTurnAt := p.turn.subshape p.indexed
  have hCarrier : (cut.joints.get b).stop = r.carrier := by
    generalize hc : r.carrier = carrier at hTurnAt ⊢
    cases hTurnAt with | fork _ hStop _ _ => exact hStop
  have hLowerLoc : Locate (.lower b) (cut.joints.get b).stop r.lower .root none p.next := by
    rw [hCarrier]
    exact p.turn.join (.lower .here)
  have hLowerAt := hLowerLoc.subshape p.indexed
  obtain ⟨_,hTimedB⟩ := p.turn.timed p.timed
  have hTimed : r.lower.Timed P (cut.joints.get b).stop ((cut.joints.get b).stop.map (crossing P b)) := by
    rw [hCarrier]
    exact hTimedB.2.2
  have hStopEq (j : Fin n) : (cut.joints.get j).stop = (t.joints.get j).stop := by simp [cut,Index.removeReady]
  have hStops (j k : Fin n) (hs : (cut.joints.get j).stop = some k) : F.UpperStop j k := by
    rw [hStopEq] at hs
    have hm : j ∈ s.order.toList := by
      by_contra hn
      rw [m.unused_stops j hn] at hs
      cases hs
    have hy := hParents j
    rw [← m.stops j hm,hs] at hy
    exact hy
  have hRays (j : Fin n) (hs : (cut.joints.get j).stop = none) : F.noUpperStop j := by
    have hm : j ∈ s.order.toList := by
      have hRead := (hAligned.read_iff (F.position j) j).mpr rfl
      exact List.mem_of_getElem? (by simpa using hRead)
    have hy := hParents j
    rw [← m.stops j hm,← hStopEq,hs] at hy
    exact hy
  have hPruned := p.nodes_perm.nodup_iff.mp (m.node_nodup hUnique)
  have hNodes := (List.nodup_cons.mp (List.nodup_cons.mp hPruned).2).2
  have hLowerJoints := hLowerLoc.joints_nodup (p.next.joints_nodup_of_nodes hNodes)
  have hFuel := r.lower.upperDepth_lt_fuel hLowerJoints
  obtain ⟨hit,hHit,hBay,hWindow⟩ := hLowerAt.descend_ready_certified hChron hGP L hSlope hTurn hr hTimed hAhead hStops hRays hFuel
  obtain ⟨shift⟩ := p.shift hit (m.node_nodup hUnique) (m.leaves_nodup hUnique) hWindow
  have hB : F.position b = i+1 := hr.adjacent.trans (by rw [hi])
  have hA' : (F.exchange a b).position a = i+1 := by simp [Frontier.exchange,hB]
  have hB' : (F.exchange a b).position b = i := by simp [Frontier.exchange,hi]
  have hSame (j : Fin n) (ha : j ≠ a) (hb : j ≠ b) : F.position j = (F.exchange a b).position j := by
    simp [Frontier.exchange,Equiv.swap_apply_def,ha,hb]
  have hTop : (r.lower.weightTree (F.exchange a b).position).top = i+2 := by
    rw [Shape.top_weightTree,hFirst]
    cases hRead : s.order[i+2]? with
    | none =>
      have hib := F.positionBound b
      have hSize := hAligned.size
      have hNot : ¬ i+2 < s.order.size := by
        intro hh
        rw [Array.getElem?_eq_getElem hh] at hRead
        cases hRead
      change n = i+2
      omega
    | some c =>
      have hc := (hAligned.read_iff (i+2) c).mp hRead
      have haC : c ≠ a := fun he => by rw [he,hi] at hc; omega
      have hbC : c ≠ b := fun he => by rw [he,hB] at hc; omega
      exact (hSame c haC hbC).symm.trans hc
  refine ⟨r,hit,shift,?_,?_,shift.charge L F.position (F.exchange a b).position i
    (m.leaves_nodup hUnique) hi hB hA' hB' hSame hTop hHit⟩
  · simp only [update,hHit,Option.map_some]
  · rw [← hFirst]
    cases hc : r.lower.first with
    | none => simpa only [hc,bayStop] using hBay
    | some c =>
      have hAheadC := hAhead c (by simpa [hc] using r.lower.first_mem)
      have hOther := bayStop_upper_correct F hChron L hSlope hTurn s.upper hParents a c hAheadC (n+1) (by omega)
      exact bay_result_unique hGP (by simpa only [hc] using hBay) hOther

end ConvexLean.EmptyTriangleClockwiseIndex
