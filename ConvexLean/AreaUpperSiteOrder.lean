import ConvexLean.AreaBucketUpperInput

/-! Sort upper hull input by the sweep coordinate and retain one physical record per lift. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

private def siteX (w : Write) : ℝ := w.lift.1.1

private def siteLE (u v : Write) : Bool := decide (siteX u ≤ siteX v)

private def compactUpperSites : List Write → Counted (List Write)
  | [] => ⟨[], 4⟩
  | w :: ws =>
    let rest := compactUpperSites ws
    let kept := match rest.out with
      | [] => [w]
      | v :: _ => if siteX w = siteX v then rest.out else w :: rest.out
    ⟨kept, rest.steps + 16⟩

private theorem mem_liftedSites_cons (w : Write) (ws : List Write) (z : Lift) :
    z ∈ liftedSites (w :: ws) ↔ w.lift = z ∨ z ∈ liftedSites ws := by
  simp [liftedSites, List.mem_cons, or_and_right, exists_or]

private theorem compactUpperSites_steps (ws : List Write) : (compactUpperSites ws).steps = 16 * ws.length + 4 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [compactUpperSites, ih, List.length_cons, Nat.mul_succ]

private theorem compactUpperSites_verified (ws : List Write)
    (hOrder : ws.Pairwise fun u v => siteX u ≤ siteX v)
    (hX : Set.InjOn (fun z : Lift => z.1.1) (liftedSites ws)) :
    let compact := (compactUpperSites ws).out
    compact.Sublist ws ∧ liftedSites compact = liftedSites ws ∧ compact.Pairwise (fun u v => siteX u < siteX v) := by
  induction ws with
  | nil => simp [compactUpperSites]
  | cons head tail ih =>
    let rest := (compactUpperSites tail).out
    obtain ⟨hLe, hTail⟩ := List.pairwise_cons.mp hOrder
    have hIncl : liftedSites tail ⊆ liftedSites (head :: tail) := by
      intro z hz
      exact (mem_liftedSites_cons _ _ _).mpr (Or.inr hz)
    obtain ⟨hSub, hSet, hStrict⟩ := ih hTail (hX.mono hIncl)
    change rest.Sublist tail at hSub
    change liftedSites rest = liftedSites tail at hSet
    change rest.Pairwise _ at hStrict
    have hConsSites : liftedSites (head :: rest) = liftedSites (head :: tail) := by
      ext z
      rw [mem_liftedSites_cons, mem_liftedSites_cons, hSet]
    have hOut (new : List Write) (hEq : (compactUpperSites (head :: tail)).out = new)
        (hNew : new.Sublist (head :: tail)) (hSites : liftedSites new = liftedSites (head :: tail))
        (hSorted : new.Pairwise fun u v => siteX u < siteX v) :
        (compactUpperSites (head :: tail)).out.Sublist (head :: tail) ∧
        liftedSites (compactUpperSites (head :: tail)).out = liftedSites (head :: tail) ∧
        (compactUpperSites (head :: tail)).out.Pairwise (fun u v => siteX u < siteX v) := by
      rw [hEq]
      exact ⟨hNew, hSites, hSorted⟩
    rcases hRest : rest with _ | ⟨first, more⟩
    · apply hOut (head :: rest) ?_ (hSub.cons_cons _) hConsSites (by simp [hRest])
      change (match rest with | [] => [head] | v :: _ => if siteX head = siteX v then rest else head :: rest) = _
      rw [hRest]
    · have hFirst : first ∈ rest := hRest.symm ▸ List.mem_cons_self
      by_cases hEqual : siteX head = siteX first
      · have hLift : head.lift = first.lift := hX ⟨head, List.mem_cons_self, rfl⟩
          ⟨first, List.mem_cons_of_mem _ (hSub.subset hFirst), rfl⟩ hEqual
        have hAll : liftedSites rest = liftedSites (head :: tail) := by
          apply Set.Subset.antisymm (hSet.symm ▸ hIncl)
          intro z hz
          rcases (mem_liftedSites_cons _ _ _).mp hz with rfl | hTailZ
          · exact ⟨first, hFirst, hLift.symm⟩
          · rwa [hSet]
        apply hOut rest ?_ (hSub.cons _) hAll hStrict
        change (match rest with | [] => [head] | v :: _ => if siteX head = siteX v then rest else head :: rest) = _
        simp [hRest, hEqual]
      · have hFirstLt : siteX head < siteX first := lt_of_le_of_ne (hLe first (hSub.subset hFirst)) hEqual
        have hOrdered : (head :: rest).Pairwise fun u v => siteX u < siteX v := by
          refine List.pairwise_cons.mpr ⟨fun w hw => ?_, hStrict⟩
          rw [hRest] at hw hStrict
          rcases List.mem_cons.mp hw with rfl | hMore
          · exact hFirstLt
          · exact hFirstLt.trans ((List.pairwise_cons.mp hStrict).1 w hMore)
        apply hOut (head :: rest) ?_ (hSub.cons_cons _) hConsSites hOrdered
        change (match rest with | [] => [head] | v :: _ => if siteX head = siteX v then rest else head :: rest) = _
        simp [hRest, hEqual]

def orderUpperSites (ws : List Write) : Counted (List Write) :=
  let sorted := Cost.sort siteLE 12 ws
  let compact := compactUpperSites sorted.out
  ⟨compact.out, sorted.steps + compact.steps + 8⟩

theorem orderUpperSites_verified (ws : List Write) (good : UpperBucketSites ws) :
    let result := orderUpperSites ws
    (∀ w ∈ result.out, w ∈ ws) ∧ liftedSites result.out = liftedSites ws ∧
      result.out.Pairwise (fun u v => u.lift.1.1 < v.lift.1.1) ∧ result.out.length ≤ ws.length ∧
      result.steps ≤ 124 * ((ws.length.log2 + 2) * max 1 ws.length) + 12 := by
  let sorted := Cost.sort siteLE 12 ws
  have hPerm := Cost.sort_perm siteLE 12 ws
  have hSites : liftedSites sorted.out = liftedSites ws := by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w, hPerm.mem_iff.mp hw, rfl⟩,
      by rintro ⟨w, hw, rfl⟩; exact ⟨w, hPerm.mem_iff.mpr hw, rfl⟩⟩
  have hOrder := Cost.sort_pairwise siteLE 12 ws
    (by intro u v w huv hvw; exact decide_eq_true ((of_decide_eq_true huv).trans (of_decide_eq_true hvw)))
    (by intro u v; simp only [siteLE, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
  obtain ⟨hFrom, hEq, hStrict⟩ := compactUpperSites_verified sorted.out
    (hOrder.imp fun h => of_decide_eq_true h) (hSites.symm ▸ good.distinctX)
  have hCost := compactUpperSites_steps sorted.out
  rw [hPerm.length_eq] at hCost
  have hSort := Cost.sort_steps_log siteLE 12 ws
  refine ⟨fun w hw => hPerm.mem_iff.mp (hFrom.subset hw), hEq.trans hSites, hStrict,
    hFrom.length_le.trans_eq hPerm.length_eq, ?_⟩
  have hCharge : ws.length ≤ (ws.length.log2 + 2) * max 1 ws.length :=
    (le_max_right 1 _).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  change sorted.steps + (compactUpperSites sorted.out).steps + 8 ≤ _
  rw [hCost]
  change sorted.steps ≤ 108 * (ws.length.log2 + 2) * max 1 ws.length at hSort
  rw [Nat.mul_assoc] at hSort
  omega

theorem orderUpperSites_indexed (ws : List Write) (good : UpperBucketSites ws) :
    let ordered := (orderUpperSites ws).out
    let lift := fun i : Fin ordered.length => (ordered.get i).lift
    StrictMono (fun i => (lift i).1.1) ∧ Set.range lift = liftedSites ws := by
  intro ordered lift
  obtain ⟨_, hSet, hOrder, _, _⟩ := orderUpperSites_verified ws good
  refine ⟨?_, ?_⟩
  · intro i j h
    exact List.pairwise_iff_getElem.mp hOrder i.val j.val i.isLt j.isLt h
  · rw [← hSet]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ordered.get i, List.get_mem _ _, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
      exact ⟨⟨i, hi⟩, congrArg Write.lift he⟩

def UpperHullOutput.transportSites {before after : List Write} (hull : UpperHullOutput before)
    (hFrom : ∀ w ∈ before, w ∈ after) (hSites : liftedSites before = liftedSites after) : UpperHullOutput after where
  rows := hull.rows
  fromInput := fun row hr => hFrom row.site (hull.fromInput row hr)
  strict := fun row hr => hSites ▸ hull.strict row hr
  completeSites := by rw [← hSites]; exact hull.completeSites
  distinctRows := hull.distinctRows
  neighborsNodup := hull.neighborsNodup
  neighborsExact := by rw [← hSites]; exact hull.neighborsExact

end
end ConvexLean.AreaBuckets
