import ConvexLean.EmptyTriangleClockwiseSweepProof
import ConvexLean.EmptyTriangleSweepBounds

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines State tick run ready initialCut initialCut_rate)
open EmptyTriangleDualBayGeometry (Frontier leftmostFrontier tick_valid ready_iff)

variable {n : Nat} {P : Input n}

theorem clockTick_charged (L : Lines n) {s : SweepState n} {F : Frontier P} (h : SweepModel F s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ (next : Frontier P) (model : SweepModel next (clockTick L s).out),
      (clockTick L s).out.cut = (tick L s.cut).out ∧ (clockTick L s).steps+model.weight ≤ h.weight+288 := by
  have hRejected (rest : List Nat) (he : (tick L s.cut).out = {s.cut with pending := rest})
      (hClock : (clockTick L s).out = {s with cut := {s.cut with pending := rest}})
      (hWork : (clockTick L s).steps = 24) :
      ∃ (next : Frontier P) (model : SweepModel next (clockTick L s).out),
        (clockTick L s).out.cut = (tick L s.cut).out ∧ (clockTick L s).steps+model.weight ≤ h.weight+288 := by
    obtain ⟨next,hValid,_⟩ := tick_valid F L s.cut h.valid hGP hSlope hTurn
    rw [he] at hValid
    have hPos (i : Fin n) : next.position i = F.position i :=
      (hValid.aligned.read_iff (F.position i) i).mp (h.valid.aligned.read i)
    have hSame : next.position = F.position := funext hPos
    have hMirrorSame : (mirror next).position = (mirror F).position := by
      funext i
      change n-1-next.position i = n-1-F.position i
      rw [hPos]
    rw [hClock]
    refine ⟨next,⟨hValid,h.upper,h.lower⟩,he.symm,?_⟩
    simp only [hWork,SweepModel.weight,hSame,hMirrorSame]
    omega
  cases hp : s.cut.pending with
  | nil =>
    have hEmpty : clockTick L s = ⟨s,4⟩ := by simp [clockTick,hp]
    rw [hEmpty]
    simp only [tick,hp]
    exact ⟨F,h,True.intro,by omega⟩
  | cons i rest =>
    cases ha : s.cut.order[i]? with
    | none => exact hRejected rest (by simp [tick,hp,ha]) (by simp [clockTick,hp,ha]) (by simp [clockTick,hp,ha])
    | some a =>
      cases hb : s.cut.order[i+1]? with
      | none => exact hRejected rest (by simp [tick,hp,ha,hb]) (by simp [clockTick,hp,ha,hb]) (by simp [clockTick,hp,ha,hb])
      | some b =>
        by_cases hon : ready L s.cut a b = true
        · have hAdj : F.position b = F.position a+1 := by
            rw [(h.valid.aligned.read_iff i a).mp ha,(h.valid.aligned.read_iff (i+1) b).mp hb]
          have hr := (ready_iff F L hSlope hTurn hGP s.cut h.valid.upper h.valid.lower hAdj).mp hon
          have hTick : clockTick L s = clockEmit L s i a b rest := by simp [clockTick,hp,ha,hb,hon]
          rw [hTick]
          refine ⟨F.exchange a b,?_⟩
          simpa [tick,hp,ha,hb,hon] using (clockEmit_charged L h hGP hSlope hTurn ha hb hp hr)
        · exact hRejected rest (by simp [tick,hp,ha,hb,hon]) (by simp [clockTick,hp,ha,hb,hon])
            (by simp [clockTick,hp,ha,hb,hon])

theorem clockRun_charged (L : Lines n) (fuel : Nat) {s : SweepState n} {F : Frontier P} (h : SweepModel F s)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    ∃ (next : Frontier P) (model : SweepModel next (clockRun L fuel s).out),
      (clockRun L fuel s).out.cut = (run L fuel s.cut).out ∧
      (clockRun L fuel s).steps+model.weight ≤ h.weight+296*fuel+4 := by
  induction fuel generalizing F s with
  | zero => exact ⟨F,h,rfl,by simp [clockRun,Nat.add_comm]⟩
  | succ fuel ih =>
    by_cases hp : s.cut.pending = []
    · have hEmpty : clockRun L (fuel+1) s = ⟨s,4⟩ := by simp [clockRun,hp]
      rw [hEmpty]
      simp only [run,List.isEmpty_iff,hp,ite_true]
      exact ⟨F,h,True.intro,by omega⟩
    · obtain ⟨next,hNext,he,hNow⟩ := clockTick_charged L h hGP hSlope hTurn
      obtain ⟨last,hLast,hEq,hLater⟩ := ih hNext
      have hRun : clockRun L (fuel+1) s = ⟨(clockRun L fuel (clockTick L s).out).out,
          (clockTick L s).steps+(clockRun L fuel (clockTick L s).out).steps+8⟩ := by simp [clockRun,hp]
      rw [hRun]
      simp only [run,List.isEmpty_iff,hp,ite_false]
      refine ⟨last,hLast,by simpa [he] using hEq,?_⟩
      change (clockTick L s).steps+(clockRun L fuel (clockTick L s).out).steps+8+hLast.weight ≤ _
      omega

theorem clockRows_quadratic_rate (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    (clockRows L ordered).steps ≤ 1300*(n+1)^2 := by
  let F := leftmostFrontier P ordered hSorted hComplete hx
  let start := initialSweep L ordered
  let fuel := 4*(n*n)+n+1
  obtain ⟨hStart⟩ := initialSweep_model L ordered hSorted hComplete hx hGP hSlope hTurn
  have href : (initialCut L ordered).out.order.toList = ordered := by simp [initialCut]
  have hLen : ordered.length = n := by simpa [initialSweep,initialCut] using hStart.valid.aligned.size
  have hWU := hStart.upper.weight_rate F.position (fun j => (F.positionBound j).le)
  have hWL := hStart.lower.weight_rate (mirror F).position (fun j => ((mirror F).positionBound j).le)
  change (hStart.upper.shape.weightTree F.position).weight ≤ 2*n*((initialCut L ordered).out.order.toList.length+1) at hWU
  change (hStart.lower.shape.weightTree (mirror F).position).weight ≤
    2*n*((initialCut L ordered).out.order.toList.reverse.length+1) at hWL
  rw [href,hLen] at hWU
  rw [href,List.length_reverse,hLen] at hWL
  have hWeight : hStart.weight ≤ 96*n*(n+1) := by
    change 24*(hStart.upper.shape.weightTree F.position).weight+24*(hStart.lower.shape.weightTree (mirror F).position).weight ≤ _
    nlinarith
  have hInit := initialCut_rate L ordered hx hSorted hTurn
  have hSetup : start.steps ≤ 400*n+52 := by
    change (initialCut L ordered).steps+
      (buildIndex (initialCut L ordered).out.upper ordered).steps+
      (buildIndex (initialCut L ordered).out.lower ordered.reverse).steps+16*ordered.length+12 ≤ _
    rw [buildIndex_rate,buildIndex_rate,List.length_reverse,hLen]
    rw [hLen] at hInit
    omega
  obtain ⟨last,hLast,_,hRun⟩ := clockRun_charged L fuel hStart hGP hSlope hTurn
  have hCross := hLast.valid.crossingCount_le
  have hClock : (clockRun L fuel start.out).steps ≤ 96*n*(n+1)+296*fuel+4 := by
    exact (Nat.le_add_right _ hLast.weight).trans (hRun.trans (by omega))
  change start.steps+(clockRun L fuel start.out).steps+16*(clockRun L fuel start.out).out.cut.crossed+16*n+8 ≤ _
  calc
    _ ≤ (400*n+52)+(96*n*(n+1)+296*fuel+4)+16*(n*n)+16*n+8 := by
      exact Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add hSetup hClock) (Nat.mul_le_mul_left 16 hCross)) _) _
    _ ≤ _ := by dsimp [fuel]; nlinarith [Nat.zero_le n,Nat.zero_le (n*n)]

end ConvexLean.EmptyTriangleClockwiseIndex
