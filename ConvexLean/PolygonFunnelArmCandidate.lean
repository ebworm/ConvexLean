import ConvexLean.PolygonFunnelArmRead
import ConvexLean.PolygonFunnelParentContact

/-! Compute, read and validate the internal candidate of either arm.
The query uses only the frame vertices and the cached persistent arm. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence

open scoped List
open BalancedStatus (Balanced size)
open MeetingTree (Tree)
open Cost (Counted)

noncomputable section

variable {n : ℕ} {P : Input n} {R : Set Point} {root p q t : Fin n}

def portalCrossingTest (P : Input n) (v t p q : Fin n) : Bool :=
  decide (orient (P.pt v) (P.pt t) (P.pt p) * orient (P.pt v) (P.pt t) (P.pt q) < 0) &&
    decide (orient (P.pt p) (P.pt q) (P.pt v) * orient (P.pt p) (P.pt q) (P.pt t) < 0)

theorem portalCrossingTest_correct (P : Input n) (v t p q : Fin n) :
    portalCrossingTest P v t p q = true ↔ VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q) := by
  simp [portalCrossingTest,VisibilityTest.Crosses]

def armTangentTest (P : Input n) (p q t : Fin n) (row : ArmCorner n) : Bool :=
  decide (orient (P.pt row.before) (P.pt row.center) (P.pt t) < 0) &&
    decide (0 < orient (P.pt row.center) (P.pt row.after) (P.pt t)) &&
      portalCrossingTest P row.center t p q

theorem armTangentTest_correct (P : Input n) (p q t : Fin n) (row : ArmCorner n) :
    armTangentTest P p q t row = true ↔
      orient (P.pt row.before) (P.pt row.center) (P.pt t) < 0 ∧
      0 < orient (P.pt row.center) (P.pt row.after) (P.pt t) ∧
      VisibilityTest.Crosses (P.pt row.center) (P.pt t) (P.pt p) (P.pt q) := by
  simp [armTangentTest,portalCrossingTest_correct,and_assoc]

def terminalArmRank (P : Input n) (c p q t : Fin n) (chain : Tree n) : Counted ℕ :=
  let dir := terminalDirection (P.pt c) (P.pt q) (P.pt p)
  let result := pivotRank (chartedArmTest P dir (P.pt t)) 32 chain
  ⟨result.out,result.steps+32⟩

/-- Find at most one internal candidate and keep its arm rank for a
persistent update after candidate selection. -/
def armTangentCandidate (P : Input n) (c p q t : Fin n) (chain : Tree n) :
    Counted (Option (ℕ × Fin n)) :=
  let rank := terminalArmRank P c p q t chain
  let read := armCornerAt chain rank.out
  let result := match read.out with
    | none => none
    | some row => if armTangentTest P p q t row then some (rank.out,row.center) else none
  ⟨result,rank.steps+read.steps+24⟩

def reflectedArmCandidate (P : Input n) (c p q t : Fin n) (chain : Tree n) :
    Counted (Option (ℕ × Fin n)) :=
  let r := armTangentCandidate (reflectedInput P) c q p t chain
  ⟨r.out,r.steps+8⟩

theorem armTangentCandidate_steps {coordinates cache : Input n} {chain : Tree n}
    (hChain : Balanced cache chain) (c p q t : Fin n) :
    (armTangentCandidate coordinates c p q t chain).steps ≤ 304*(size chain).log2+252 := by
  have hPivot := pivotRank_steps_log hChain
    (chartedArmTest coordinates (terminalDirection (coordinates.pt c) (coordinates.pt q) (coordinates.pt p))
      (coordinates.pt t)) 32
  have hRead := armCornerAt_steps hChain (terminalArmRank coordinates c p q t chain).out
  change (terminalArmRank coordinates c p q t chain).steps +
    (armCornerAt chain (terminalArmRank coordinates c p q t chain).out).steps + 24 ≤ _
  unfold terminalArmRank
  dsimp only [terminalArmRank] at hRead ⊢
  omega

theorem reflectedArmCandidate_steps {coordinates cache : Input n} {chain : Tree n}
    (hChain : Balanced cache chain) (c p q t : Fin n) :
    (reflectedArmCandidate coordinates c p q t chain).steps ≤ 304*(size chain).log2+260 := by
  have h := armTangentCandidate_steps (coordinates := reflectedInput coordinates) hChain c q p t
  unfold reflectedArmCandidate
  dsimp only
  omega

/-- Every accepted candidate really occurs at its given internal rank and
has a visible segment to the target. -/
theorem armTangentCandidate_sound (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {cache : Input n}
    {chain : Tree n} (hChain : Balanced cache chain) (hLines : chain.lines = B.leftArm)
    {k : ℕ} {v : Fin n} (hOut : (armTangentCandidate P B.cusp p q t chain).out = some (k,v)) :
    chain.lines[k]? = some v ∧ v ∈ B.leftArm ∧ Sees R (P.pt v) (P.pt t) := by
  let rank := (terminalArmRank P B.cusp p q t chain).out
  cases hRead : (armCornerAt chain rank).out with
  | none => simp [armTangentCandidate,← show rank = (terminalArmRank P B.cusp p q t chain).out from rfl,hRead] at hOut
  | some row =>
    have hCalc : (if armTangentTest P p q t row then some (rank,row.center) else none) = some (k,v) := by
      simpa only [armTangentCandidate,← show rank = (terminalArmRank P B.cusp p q t chain).out from rfl,hRead] using hOut
    by_cases hAccept : armTangentTest P p q t row = true
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa only [ite_eq_left hAccept] using hCalc))
      obtain ⟨pre,post,hList,hRank⟩ := armCornerAt_to_list hChain hRead
      have hTrip : [row.before,row.center,row.after] <:+: B.leftArm := ⟨pre,post,by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using (hLines.symm.trans hList).symm⟩
      obtain ⟨hIn,hOutgoing,hCross⟩ := (armTangentTest_correct P p q t row).mp hAccept
      refine ⟨?_,hTrip.subset (by simp),G.visible_left B hTrip hIn hOutgoing hCross⟩
      rw [hRank,hList,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rfl
    · simp [hAccept] at hCalc

/-- When the actual parent is internal to this arm, its exact rank and
vertex survive the indexed read and validation. -/
theorem armTangentCandidate_complete (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {cache : Input n}
    {chain : Tree n} (hChain : Balanced cache chain) (hLines : chain.lines = B.leftArm)
    {a v b : Fin n} {pre post : List (Fin n)} (hList : chain.lines = pre ++ a :: v :: b :: post)
    (hParent : F.paths t = F.paths v ++ [t])
    (hCross : VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q)) :
    (armTangentCandidate P B.cusp p q t chain).out = some (pre.length+1,v) := by
  obtain ⟨z,hLeg,hPortal⟩ := hCross.intersection
  obtain ⟨_,_,_,hTerminal⟩ := G.winding_geometry B
  have hRank := (leftArmRank_actual_verified B G.sides G.generalPosition G.distinctAbscissae G.leftNeighborhood
    G.compact G.exteriorConnected G.exteriorFarLeft G.split G.rootNear G.farConnected G.anchor
    G.triangleInFar G.negativeSide hTerminal.ne' hChain hLines hList hParent hPortal hLeg).1
  change (terminalArmRank P B.cusp p q t chain).out = pre.length+1 at hRank
  have hTrip : [a,v,b] <:+: B.leftArm := ⟨pre,post,by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using (hLines.symm.trans hList).symm⟩
  obtain ⟨hIn,hOut⟩ := B.left_arm_actual_tangent_signs G.sides G.generalPosition G.distinctAbscissae
    G.leftNeighborhood G.compact G.exteriorConnected G.exteriorFarLeft G.split G.rootNear G.farConnected
    G.anchor G.triangleInFar G.negativeSide hTrip hParent hPortal hLeg
  have hAccept := (armTangentTest_correct P p q t ⟨a,v,b⟩).mpr ⟨hIn,hOut,hCross⟩
  simp only [armTangentCandidate,hRank,armCornerAt_of_list hChain hList,hAccept,ite_true]

/-- The same runtime query in reflected coordinates certifies sight and
the exact arm rank in the original right arm. -/
theorem reflectedArmCandidate_sound (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {cache : Input n}
    {chain : Tree n} (hChain : Balanced cache chain) (hLines : chain.lines = B.rightArm)
    {k : ℕ} {v : Fin n} (hOut : (reflectedArmCandidate P B.cusp p q t chain).out = some (k,v)) :
    chain.lines[k]? = some v ∧ v ∈ B.rightArm ∧ Sees R (P.pt v) (P.pt t) := by
  obtain ⟨hr,hv,hSee⟩ := armTangentCandidate_sound G.reflected B.reflectedSwapped hChain hLines hOut
  exact ⟨hr,hv,(sees_reflected_iff _ _).mp hSee⟩

theorem reflectedArmCandidate_complete (G : FunnelFace P R root p q t)
    {F : RootPaths P R root} (B : FunnelBoundary F p q) {cache : Input n}
    {chain : Tree n} (hChain : Balanced cache chain) (hLines : chain.lines = B.rightArm)
    {a v b : Fin n} {pre post : List (Fin n)} (hList : chain.lines = pre ++ a :: v :: b :: post)
    (hParent : F.paths t = F.paths v ++ [t])
    (hCross : VisibilityTest.Crosses (P.pt v) (P.pt t) (P.pt p) (P.pt q)) :
    (reflectedArmCandidate P B.cusp p q t chain).out = some (pre.length+1,v) := by
  apply armTangentCandidate_complete G.reflected B.reflectedSwapped hChain hLines hList hParent
  change VisibilityTest.Crosses (reflect (P.pt v)) (reflect (P.pt t)) (reflect (P.pt q)) (reflect (P.pt p))
  rcases hCross with ⟨hA,hB⟩
  constructor
  · rw [orient_reflect,orient_reflect,neg_mul_neg,mul_comm]
    exact hA
  · rw [orient_reflect,orient_reflect,orient_swap (P.pt q),orient_swap (P.pt q),neg_neg,neg_neg]
    exact hB

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelSequence
