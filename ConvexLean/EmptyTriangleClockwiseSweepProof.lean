import ConvexLean.EmptyTriangleClockwiseSweep
import ConvexLean.EmptyTriangleClockwiseLowerStep

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines State emit tick run sweepRows ready initialCut)
open EmptyTriangleDualBayGeometry (Frontier leftmostFrontier leftmost_valid emit_valid tick_valid ready_iff)

variable {n : Nat} {P : Input n}

structure SweepModel (F : Frontier P) (s : SweepState n) where
  valid : F.ValidCut s.cut
  upper : Model P s.upper s.cut.order.toList s.cut.upper
  lower : Model (antipodal P) s.lower s.cut.order.toList.reverse s.cut.lower

def SweepModel.weight {s : SweepState n} {F : Frontier P} (h : SweepModel F s) : Nat :=
  24*(h.upper.shape.weightTree F.position).weight+24*(h.lower.shape.weightTree (mirror F).position).weight

theorem initialSweep_model (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    Nonempty (SweepModel (leftmostFrontier P ordered hSorted hComplete hx) (initialSweep L ordered).out) := by
  obtain ⟨hUpper⟩ := buildInitialUpper_model L ordered hSorted hComplete hx hGP hSlope hTurn
  obtain ⟨hLower⟩ := buildInitialLower_model L ordered hSorted hComplete hx hGP hSlope hTurn
  have he : (initialCut L ordered).out.order.toList = ordered := by simp [initialCut]
  refine ⟨⟨leftmost_valid L ordered hSorted hComplete hx hTurn,?_,?_⟩⟩
  · simpa only [initialSweep,he] using hUpper
  · simpa only [initialSweep,he] using hLower

theorem clockEmit_charged (L : Lines n) {s : SweepState n} {F : Frontier P} (h : SweepModel F s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {i : Nat} {a b : Fin n} {rest : List Nat} (ha : s.cut.order[i]? = some a) (hb : s.cut.order[i+1]? = some b)
    (hp : s.cut.pending = i::rest) (hr : F.Ready a b) :
    ∃ model : SweepModel (F.exchange a b) (clockEmit L s i a b rest).out,
      (clockEmit L s i a b rest).out.cut = (emit L s.cut i a b rest).out ∧
      (clockEmit L s i a b rest).steps+model.weight ≤ h.weight+288 := by
  have hn := aligned_order_nodup h.valid.aligned
  obtain ⟨r,hit,shift,hUp,hUpRef,hUpCharge⟩ := h.upper.upper_step h.valid.aligned h.valid.upper h.valid.chronology hGP L
    hSlope hTurn ha hr hn
  obtain ⟨upperModel⟩ := shift.after_swap_model h.upper hn ha hb
  obtain ⟨lower,down,lowerModel,hDown,hDownRef,hDownCharge⟩ := h.lower.lower_step h.valid.aligned h.valid.lower
    h.valid.chronology hGP L hSlope hTurn ha hb hr
  have hNext := clockEmit_refines L s i a b rest hUp hDown hUpRef hDownRef
  have hShape := upperModel.indexed.shape_unique shift.indexed
  rw [← hShape] at hUpCharge
  rw [hNext]
  let mUpper : Model P ((s.upper.removeReady a b).insert hit.edge a hit.stop)
      (emit L s.cut i a b rest).out.order.toList (emit L s.cut i a b rest).out.upper := by
    simpa only [emit,hUpRef] using upperModel
  let mLower : Model (antipodal P) lower (emit L s.cut i a b rest).out.order.toList.reverse
      (emit L s.cut i a b rest).out.lower := by
    simpa only [emit,hDownRef] using lowerModel
  let next : SweepModel (F.exchange a b) ⟨(emit L s.cut i a b rest).out,_,lower⟩ :=
    ⟨emit_valid F L s.cut h.valid hGP hSlope hTurn ha hb hp hr,mUpper,mLower⟩
  have hUpperShape : mUpper.shape = upperModel.shape := mUpper.indexed.shape_unique upperModel.indexed
  have hLowerShape : mLower.shape = lowerModel.shape := mLower.indexed.shape_unique lowerModel.indexed
  refine ⟨next,rfl,?_⟩
  change (clockEmit L s i a b rest).steps+
      (24*(mUpper.shape.weightTree (F.exchange a b).position).weight+
        24*(mLower.shape.weightTree (mirror (F.exchange a b)).position).weight) ≤ h.weight+288
  rw [hUpperShape,hLowerShape]
  simp only [clockEmit,hUp,hDown,SweepModel.weight]
  omega

theorem clockEmit_model (L : Lines n) {s : SweepState n} {F : Frontier P} (h : SweepModel F s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    {i : Nat} {a b : Fin n} {rest : List Nat} (ha : s.cut.order[i]? = some a) (hb : s.cut.order[i+1]? = some b)
    (hp : s.cut.pending = i::rest) (hr : F.Ready a b) :
    Nonempty (SweepModel (F.exchange a b) (clockEmit L s i a b rest).out) ∧
      (clockEmit L s i a b rest).out.cut = (emit L s.cut i a b rest).out := by
  obtain ⟨model,hRef,_⟩ := clockEmit_charged L h hGP hSlope hTurn ha hb hp hr
  exact ⟨⟨model⟩,hRef⟩

theorem clockTick_model (L : Lines n) {s : SweepState n} {F : Frontier P} (h : SweepModel F s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ next : Frontier P, Nonempty (SweepModel next (clockTick L s).out) ∧
      (clockTick L s).out.cut = (tick L s.cut).out := by
  have hRejected (rest : List Nat) (he : (tick L s.cut).out = {s.cut with pending := rest}) :
      ∃ next : Frontier P, Nonempty (SweepModel next {s with cut := {s.cut with pending := rest}}) ∧
        ({s with cut := {s.cut with pending := rest}} : SweepState n).cut = (tick L s.cut).out := by
    obtain ⟨next,hValid,_⟩ := tick_valid F L s.cut h.valid hGP hSlope hTurn
    exact ⟨next,⟨⟨he ▸ hValid,h.upper,h.lower⟩⟩,he.symm⟩
  cases hp : s.cut.pending with
  | nil => exact ⟨F,by simpa [clockTick,hp] using (Nonempty.intro h),by simp [clockTick,tick,hp]⟩
  | cons i rest =>
    cases ha : s.cut.order[i]? with
    | none =>
      simpa only [clockTick,tick,hp,ha] using hRejected rest (by simp [tick,hp,ha])
    | some a =>
      cases hb : s.cut.order[i+1]? with
      | none =>
        simpa only [clockTick,tick,hp,ha,hb] using hRejected rest (by simp [tick,hp,ha,hb])
      | some b =>
        by_cases hon : ready L s.cut a b = true
        · have hAdj : F.position b = F.position a+1 := by
            rw [(h.valid.aligned.read_iff i a).mp ha,(h.valid.aligned.read_iff (i+1) b).mp hb]
          have hr := (ready_iff F L hSlope hTurn hGP s.cut h.valid.upper h.valid.lower hAdj).mp hon
          refine ⟨F.exchange a b,?_⟩
          simpa [clockTick,tick,hp,ha,hb,hon] using (clockEmit_model L h hGP hSlope hTurn ha hb hp hr)
        · simpa [clockTick,tick,hp,ha,hb,hon] using hRejected rest (by simp [tick,hp,ha,hb,hon])

theorem clockRun_model (L : Lines n) (fuel : Nat) {s : SweepState n} {F : Frontier P} (h : SweepModel F s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ next : Frontier P, Nonempty (SweepModel next (clockRun L fuel s).out) ∧
      (clockRun L fuel s).out.cut = (run L fuel s.cut).out := by
  induction fuel generalizing F s with
  | zero => exact ⟨F,⟨h⟩,rfl⟩
  | succ fuel ih =>
    by_cases hp : s.cut.pending = []
    · exact ⟨F,by simpa [clockRun,hp] using (Nonempty.intro h),by simp [clockRun,run,hp]⟩
    · obtain ⟨next,⟨hNext⟩,he⟩ := clockTick_model L h hGP hSlope hTurn
      obtain ⟨last,hLast,hEq⟩ := ih hNext
      exact ⟨last,by simpa [clockRun,hp] using hLast,by simpa [clockRun,run,hp,he] using hEq⟩

theorem clockRows_refines (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    (clockRows L ordered).out = (sweepRows L ordered).out := by
  obtain ⟨hInit⟩ := initialSweep_model L ordered hSorted hComplete hx hGP hSlope hTurn
  obtain ⟨_,_,he⟩ := clockRun_model L (4*(n*n)+n+1) hInit hGP hSlope hTurn
  change (clockRun L (4*(n*n)+n+1) (initialSweep L ordered).out).out.cut.output.map List.reverse = _
  rw [he]
  rfl

end ConvexLean.EmptyTriangleClockwiseIndex
