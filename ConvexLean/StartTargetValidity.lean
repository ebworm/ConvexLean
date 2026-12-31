import ConvexLean.StartDriver
import ConvexLean.RunAcceptance
import ConvexLean.PoolIntervals

/-! A local gap guarantee propagates through the final window pass
and the two tagged runs. -/

namespace ConvexLean.StartWindows

variable {n : Nat}

def SelectsGlobal (P : Input n) (select : WindowSelector n) : Prop :=
  ∀ width t, 4 ≤ t → ∀ hWidth : 0 < width, ∀ group : List (Mark n),
    group.Pairwise (fun a b => block width a = block width b) → ∀ mark,
      mark ∈ (select width t (roundPool P width t hWidth group).out).out → mark ∈ globalMarks P

theorem fastWindowSelector_selectsGlobal (P : Input n) (hx : Function.Injective fun i => (P.pt i).1) :
    SelectsGlobal P (IntervalEndpoints.fastWindowSelector P (RayRank.sortedMarks (CrossingBound.pairSlopes P))) := by
  intro width t hT hWidth group hSorted mark hm
  let anchor := group.head?.getD mark
  have hBlock : ∀ x ∈ group, block width x = block width anchor := by
    cases group with
    | nil => simp
    | cons first rest =>
      intro x hx
      change block width x = block width first
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact ((List.pairwise_cons.mp hSorted).1 x hx).symm
  obtain ⟨cap, hCap⟩ := exists_nat_ge (5832 * CrossingBound.phi (2 * width : Nat) t)
  exact (globalMarks_mem P mark).mpr
    ((IntervalEndpoints.fastWindowSelector_window hx width t hWidth (by omega)
      group anchor hBlock hCap).1 mark hm)

theorem startPass_global {P : Input n} {select : WindowSelector n} (hGlobal : SelectsGlobal P select)
    (width t : Nat) (hT : 4 ≤ t) (hWidth : 0 < width) (current : List (Mark n)) {mark : Mark n}
    (hm : mark ∈ (startPass P select width t hWidth current).out) : mark ∈ globalMarks P := by
  change mark ∈ (uniqueMarks
    (runGroups P select width t hWidth (blockGroups width current).out).out).out at hm
  have hIn := (uniqueMarks_mem _ _).mp hm
  obtain ⟨g, hGroup, hg⟩ := (runGroups_mem P select width t hWidth _ mark).mp hIn
  have hSame := (blockGroups_spec width current).2.homogeneous g hGroup
  have hOrder : g.Pairwise (fun m m' => block width m = block width m') :=
    List.pairwise_iff_getElem.mpr fun i j hi hj _ => hSame _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  exact hGlobal width t hT hWidth g hOrder mark hg

theorem selectStarts_global {P : Input n} {select : WindowSelector n} (hGlobal : SelectsGlobal P select)
    (sorted : Array ℝ) (d last : Nat) (hd : 0 < d) {mark : Mark n}
    (hm : mark ∈ (selectStarts P select sorted d last hd).out) : mark ∈ globalMarks P := by
  change mark ∈ (stageInput P select d hd (initialMarks P sorted (scaleWidth d 0)).out (last + 1)) at hm
  rw [stageInput_out] at hm
  exact startPass_global hGlobal _ _ (scale_ge_four last) _ _ hm

def StartTargets.Global (P : Input n) : StartTargets n → Prop
  | .initial _ => True
  | .finite marks => ∀ mark ∈ marks, mark.mark ∈ globalMarks (inRun P mark.tag)

theorem chooseTargets_global (P : Input n) (method : TestMethod)
    (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ) (U : Nat)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag)) :
    (chooseTargets P method select sorted U).out.Global P := by
  unfold chooseTargets
  split
  · trivial
  · dsimp only
    split
    · rename_i hd
      split
      · trivial
      · intro mark hm
        have hi := (selectBothRuns_mem P select sorted _ _ hd mark).mp hm
        exact selectStarts_global (hGlobal mark.tag) _ _ _ _ hi
    · trivial

theorem startDriver_global (P : Input n) (method : TestMethod)
    (select : Bool → WindowSelector n) (sorted : Bool → Array ℝ)
    (hGlobal : ∀ tag, SelectsGlobal (inRun P tag) (select tag)) :
    (startDriver P method select sorted).out.2.Global P :=
  chooseTargets_global P method select sorted _ hGlobal

end ConvexLean.StartWindows
