import ConvexLean.PolygonFunnelRayConeOrder

/-! Two angular successor searches suffice for all positive outward
intersections leaving a fixed blocker. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

structure WindowRayHit (n : ℕ) where
  target : Fin n
  sideParameter : ℝ
  rayParameter : ℝ

private def childHalf (P : Input n) (a u : Fin n) : ℕ := Directions.half P (u,a)

private def halfSlopeKey (half : ℕ) (m : ℝ) : RayDirectionKey :=
  toLex (half,((m : WithBot ℝ) : WithTop (WithBot ℝ)))

private def halfStart (a p : Point) (half : ℕ) : RayDirectionKey :=
  if (half = 0 ∧ a.1 < p.1) ∨ (half = 1 ∧ p.1 < a.1) then halfSlopeKey half (slope a p)
  else toLex (half,((⊥ : WithBot ℝ) : WithTop (WithBot ℝ)))

private theorem halfStart_half (a p : Point) (half : ℕ) : (ofLex (halfStart a p half)).1 = half := by
  unfold halfStart
  split_ifs <;> rfl

private theorem child_key_half (a u : Fin n) : (ofLex (childRayKey P a u)).1 = childHalf P a u := rfl

private theorem child_key_eq_half_slope (a u : Fin n) :
    childRayKey P a u = halfSlopeKey (childHalf P a u) (slope (P.pt u) (P.pt a)) := rfl

private theorem halfSlopeKey_lt (half : ℕ) (s t : ℝ) :
    halfSlopeKey half s < halfSlopeKey half t ↔ s < t := by
  simp [halfSlopeKey,Prod.Lex.toLex_lt_toLex]

private theorem lex_first_mono {u v : RayDirectionKey} (h : u ≤ v) : (ofLex u).1 ≤ (ofLex v).1 := by
  rcases h.lt_or_eq with h | rfl
  · have hLex : (ofLex u).1 < (ofLex v).1 ∨ (ofLex u).1 = (ofLex v).1 ∧ (ofLex u).2 < (ofLex v).2 :=
      Prod.Lex.toLex_lt_toLex.mp (show toLex (ofLex u) < toLex (ofLex v) from h)
    exact hLex.elim le_of_lt fun h => h.1.le
  · exact le_rfl

private theorem childHalf_sign (a u : Fin n) (hX : (P.pt a).1 ≠ (P.pt u).1) :
    (childHalf P a u = 0 ∧ 0 < (P.pt a).1-(P.pt u).1) ∨
      (childHalf P a u = 1 ∧ (P.pt a).1-(P.pt u).1 < 0) := by
  rcases lt_or_gt_of_ne hX with h | h
  · exact Or.inr ⟨by simp [childHalf,Directions.half,h.not_gt],sub_neg.mpr h⟩
  · exact Or.inl ⟨by simp [childHalf,Directions.half,h],sub_pos.mpr h⟩

private theorem matching_angular_half {a u v : Fin n} (hU : (P.pt a).1 ≠ (P.pt u).1)
    (hV : (P.pt a).1 ≠ (P.pt v).1) (h : childHalf P a u = childHalf P a v) :
    0 < ((P.pt a).1-(P.pt u).1)*((P.pt a).1-(P.pt v).1) := by
  rcases childHalf_sign (P := P) a u hU with ⟨hu,hu'⟩ | ⟨hu,hu'⟩ <;>
    rcases childHalf_sign (P := P) a v hV with ⟨hv,hv'⟩ | ⟨hv,hv'⟩
  · exact mul_pos hu' hv'
  · simp [hu,hv] at h
  · simp [hu,hv] at h
  · exact mul_pos_of_neg_of_neg hu' hv'

private theorem same_sector_start (a u : Fin n) (p : Point) (hX : (P.pt a).1 ≠ (P.pt u).1) :
    ((childHalf P a u = 0 ∧ (P.pt a).1 < p.1) ∨ (childHalf P a u = 1 ∧ p.1 < (P.pt a).1)) ↔
      0 < (p.1-(P.pt a).1)*((P.pt a).1-(P.pt u).1) := by
  rcases childHalf_sign (P := P) a u hX with ⟨hu,hu'⟩ | ⟨hu,hu'⟩
  · simp [hu,hu',sub_pos]
  · simp [hu,mul_pos_iff,hu',hu'.not_gt,sub_neg]

private theorem needed_slope_from_hit {v a p q : Point} (hX : a.1 ≠ v.1) (hSide : 0 < orient a p q)
    (hSame : 0 < (p.1-a.1)*(a.1-v.1)) {t s : ℝ}
    (hHit : (raySideIntersection v a p q).out = some (t,s)) : slope a p < slope v a := by
  have hp : p.1 ≠ a.1 := by intro he; simp [he] at hSame
  have hLow := ((raySideIntersection_exists_iff_cone hX hSide).mp ⟨t,s,hHit⟩).1
  have hOrientation : orient v a p = ((a.1-v.1)*(p.1-a.1))*(slope a p-slope v a) := by
    unfold orient slope
    field_simp [sub_ne_zero.mpr hX,sub_ne_zero.mpr hp]
    ring
  rw [hOrientation] at hLow
  have hSame' : 0 < (a.1-v.1)*(p.1-a.1) := by rwa [mul_comm]
  exact sub_neg.mp ((mul_neg_iff.mp hLow).resolve_right (fun h => hSame'.not_gt h.1)).2

private theorem halfStart_before_hit {a u : Fin n} {p q : Point} (hX : (P.pt a).1 ≠ (P.pt u).1)
    (hSide : 0 < orient (P.pt a) p q) {t s : ℝ}
    (hHit : (raySideIntersection (P.pt u) (P.pt a) p q).out = some (t,s)) :
    halfStart (P.pt a) p (childHalf P a u) < childRayKey P a u := by
  rw [child_key_eq_half_slope]
  unfold halfStart
  split_ifs with hCondition
  · rw [halfSlopeKey_lt]
    exact needed_slope_from_hit hX hSide ((same_sector_start a u p hX).mp hCondition) hHit
  · simp only [halfSlopeKey,Prod.Lex.toLex_lt_toLex,lt_irrefl,false_or,true_and]
    exact WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)

private theorem halfStart_after_slope {a u : Fin n} {p : Point} (hX : (P.pt a).1 ≠ (P.pt u).1)
    (hLower : halfStart (P.pt a) p (childHalf P a u) < childRayKey P a u)
    (hSame : 0 < (p.1-(P.pt a).1)*((P.pt a).1-(P.pt u).1)) : slope (P.pt a) p < slope (P.pt u) (P.pt a) := by
  rw [child_key_eq_half_slope,halfStart,ite_eq_left ((same_sector_start a u p hX).mpr hSame),halfSlopeKey_lt] at hLower
  exact hLower

private theorem first_found_least {α β : Type} [LinearOrder β] (key : α → β) (limit : β)
    {xs : List α} (h : xs.Pairwise fun u v => key u < key v) {v : α}
    (hFound : xs.find? (fun u => decide (limit < key u)) = some v) :
    v ∈ xs ∧ limit < key v ∧ ∀ u ∈ xs, limit < key u → key v ≤ key u := by
  induction xs with
  | nil => cases hFound
  | cons u xs ih =>
    obtain ⟨hHead,hTail⟩ := List.pairwise_cons.mp h
    by_cases hU : limit < key u
    · have hv : u = v := by simpa [List.find?,hU] using hFound
      subst v
      refine ⟨List.mem_cons_self,hU,?_⟩
      intro w hw _
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact (hHead w hw).le
    · have hRec : xs.find? (fun u => decide (limit < key u)) = some v := by simpa [List.find?,hU] using hFound
      obtain ⟨hv,hGreater,hMinimal⟩ := ih hTail hRec
      refine ⟨List.mem_cons_of_mem _ hv,hGreater,?_⟩
      intro w hw hW
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (hU hW).elim
      · exact hMinimal w hw hW

def firstHalfWindowRayHit (P : Input n) (a : Fin n) (p q : Point) (half : ℕ) (tree : Tree n) :
    Counted (Option (WindowRayHit n)) :=
  let next := firstChildRayAfter P a (halfStart (P.pt a) p half) tree
  match next.out with
  | none => ⟨none,next.steps+16⟩
  | some u =>
    let hit := raySideIntersection (P.pt u) (P.pt a) p q
    ⟨hit.out.map (fun pair => ⟨u,pair.1,pair.2⟩),next.steps+hit.steps+16⟩

private theorem firstHalfWindowRayHit_out (P : Input n) (a : Fin n) (p q : Point) (half : ℕ) (tree : Tree n) :
    (firstHalfWindowRayHit P a p q half tree).out =
      (firstChildRayAfter P a (halfStart (P.pt a) p half) tree).out.bind fun u =>
        (raySideIntersection (P.pt u) (P.pt a) p q).out.map (fun pair => ⟨u,pair.1,pair.2⟩) := by
  cases hNext : (firstChildRayAfter P a (halfStart (P.pt a) p half) tree).out <;>
    simp [firstHalfWindowRayHit,hNext]

theorem firstHalfWindowRayHit_steps (P : Input n) (a : Fin n) (p q : Point) (half : ℕ) {tree : Tree n}
    (h : Balanced P tree) (hOrder : RayChildrenOrdered P a tree) :
    (firstHalfWindowRayHit P a p q half tree).steps ≤ 176*(size tree).log2+176 := by
  have hSearch := (firstChildRayAfter_verified h hOrder (halfStart (P.pt a) p half)).2
  simp only [firstHalfWindowRayHit]
  split
  · dsimp only
    omega
  · rename_i u _
    have hIntersect := raySideIntersection_steps (P.pt u) (P.pt a) p q
    dsimp only
    omega

theorem firstHalfWindowRayHit_sound {a : Fin n} {p q : Point} {half : ℕ} {tree : Tree n}
    (h : Balanced P tree) (hOrder : RayChildrenOrdered P a tree) {hit : WindowRayHit n}
    (hResult : (firstHalfWindowRayHit P a p q half tree).out = some hit) :
    hit.target ∈ tree.lines ∧
      (raySideIntersection (P.pt hit.target) (P.pt a) p q).out = some (hit.sideParameter,hit.rayParameter) := by
  rw [firstHalfWindowRayHit_out] at hResult
  obtain ⟨target,hFound,hRay⟩ := Option.bind_eq_some_iff.mp hResult
  have hFind := (firstChildRayAfter_verified h hOrder (halfStart (P.pt a) p half)).1.symm.trans hFound
  have hMem := (first_found_least (childRayKey P a) (halfStart (P.pt a) p half) hOrder hFind).1
  obtain ⟨pair,hRun,hEq⟩ := Option.map_eq_some_iff.mp hRay
  cases hEq
  exact ⟨hMem,by simpa using hRun⟩

theorem firstHalfWindowRayHit_complete {a u : Fin n} {p q : Point} {tree : Tree n}
    (h : Balanced P tree) (hOrder : RayChildrenOrdered P a tree)
    (hX : Function.Injective fun i => (P.pt i).1) (hNoSelf : a ∉ tree.lines)
    (hSide : 0 < orient (P.pt a) p q) (hu : u ∈ tree.lines) {t s : ℝ}
    (hRun : (raySideIntersection (P.pt u) (P.pt a) p q).out = some (t,s)) :
    ∃ hit, (firstHalfWindowRayHit P a p q (childHalf P a u) tree).out = some hit ∧ hit.sideParameter ≤ t := by
  let half := childHalf P a u
  let lower := halfStart (P.pt a) p half
  have hUX : (P.pt a).1 ≠ (P.pt u).1 := fun he => hNoSelf (hX he ▸ hu)
  have hLower := halfStart_before_hit hUX hSide hRun
  have hFind := (firstChildRayAfter_verified h hOrder lower).1
  cases hNext : (firstChildRayAfter P a lower tree).out with
  | none => exact ((List.find?_eq_none.mp (hFind.symm.trans hNext) u hu) (decide_eq_true hLower)).elim
  | some v =>
    obtain ⟨hv,hAfter,hFirst⟩ := first_found_least (childRayKey P a) lower hOrder (hFind.symm.trans hNext)
    have hKeyOrder := hFirst u hu hLower
    have hHalfUpper := lex_first_mono hKeyOrder
    rw [child_key_half,child_key_half] at hHalfUpper
    have hHalfLower := lex_first_mono hAfter.le
    rw [halfStart_half,child_key_half] at hHalfLower
    have hHalf : childHalf P a v = childHalf P a u := le_antisymm hHalfUpper hHalfLower
    have hVX : (P.pt a).1 ≠ (P.pt v).1 := fun he => hNoSelf (hX he ▸ hv)
    have hSame := matching_angular_half hUX hVX hHalf.symm
    have hCut : halfStart (P.pt a) p (childHalf P a v) < childRayKey P a v := by rw [hHalf]; exact hAfter
    have hSlope : slope (P.pt v) (P.pt a) ≤ slope (P.pt u) (P.pt a) := by
      by_contra! hBad
      apply hKeyOrder.not_gt
      rw [child_key_eq_half_slope,child_key_eq_half_slope,hHalf,halfSlopeKey_lt]
      exact hBad
    obtain ⟨newTime,newRay,hHit,hEarlier⟩ := earlier_sector_intersection hSide hSame
      (halfStart_after_slope hVX hCut) hSlope hRun
    refine ⟨⟨v,newTime,newRay⟩,?_,hEarlier⟩
    rw [firstHalfWindowRayHit_out]
    change ((firstChildRayAfter P a lower tree).out.bind _) = _
    simp only [hNext,Option.bind_some,hHit,Option.map_some]

private def earlierWindowRayHit : Option (WindowRayHit n) → Option (WindowRayHit n) → Option (WindowRayHit n)
  | none, r => r
  | l, none => l
  | some l, some r => if l.sideParameter ≤ r.sideParameter then some l else some r

private theorem earlierWindowRayHit_choice (l r : Option (WindowRayHit n)) {hit : WindowRayHit n}
    (h : earlierWindowRayHit l r = some hit) : l = some hit ∨ r = some hit := by
  cases l <;> cases r <;> simp only [earlierWindowRayHit] at h ⊢
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h
  · split_ifs at h with hOrder
    · exact Or.inl h
    · exact Or.inr h

private theorem earlierWindowRayHit_lower (l r : Option (WindowRayHit n)) {hit : WindowRayHit n}
    (h : l = some hit ∨ r = some hit) :
    ∃ out, earlierWindowRayHit l r = some out ∧ out.sideParameter ≤ hit.sideParameter := by
  rcases h with rfl | rfl
  · cases r with
    | none => exact ⟨hit,rfl,le_rfl⟩
    | some other =>
      simp only [earlierWindowRayHit]
      split_ifs with hOrder
      · exact ⟨hit,rfl,le_rfl⟩
      · exact ⟨other,rfl,(lt_of_not_ge hOrder).le⟩
  · cases l with
    | none => exact ⟨hit,rfl,le_rfl⟩
    | some other =>
      simp only [earlierWindowRayHit]
      split_ifs with hOrder
      · exact ⟨other,rfl,hOrder⟩
      · exact ⟨hit,rfl,le_rfl⟩

/-- Test only the first outgoing child after the start in each
horizontal half-plane, then keep the earlier valid intersection. -/
def firstWindowRayHit (P : Input n) (a : Fin n) (p q : Point) (tree : Tree n) : Counted (Option (WindowRayHit n)) :=
  let positive := firstHalfWindowRayHit P a p q 0 tree
  let negative := firstHalfWindowRayHit P a p q 1 tree
  ⟨earlierWindowRayHit positive.out negative.out,positive.steps+negative.steps+16⟩

theorem firstWindowRayHit_verified {a : Fin n} {p q : Point} {tree : Tree n}
    (h : Balanced P tree) (hOrder : RayChildrenOrdered P a tree)
    (hX : Function.Injective fun i => (P.pt i).1) (hNoSelf : a ∉ tree.lines)
    (hSide : 0 < orient (P.pt a) p q) :
    let result := firstWindowRayHit P a p q tree
    (∀ hit, result.out = some hit → hit.target ∈ tree.lines ∧
      (raySideIntersection (P.pt hit.target) (P.pt a) p q).out = some (hit.sideParameter,hit.rayParameter)) ∧
    (∀ u ∈ tree.lines, ∀ t s, (raySideIntersection (P.pt u) (P.pt a) p q).out = some (t,s) →
      ∃ hit, result.out = some hit ∧ hit.sideParameter ≤ t) ∧
    result.steps ≤ 352*(size tree).log2+368 := by
  let pos := (firstHalfWindowRayHit P a p q 0 tree).out
  let neg := (firstHalfWindowRayHit P a p q 1 tree).out
  refine ⟨?_,?_,?_⟩
  · intro hit hHit
    rcases earlierWindowRayHit_choice pos neg hHit with hPos | hNeg
    · exact firstHalfWindowRayHit_sound h hOrder hPos
    · exact firstHalfWindowRayHit_sound h hOrder hNeg
  · intro u hu t s hHit
    have hUX : (P.pt a).1 ≠ (P.pt u).1 := fun he => hNoSelf (hX he ▸ hu)
    obtain ⟨hit,hFound,hTime⟩ := firstHalfWindowRayHit_complete h hOrder hX hNoSelf hSide hu hHit
    have hMember : pos = some hit ∨ neg = some hit := by
      rcases childHalf_sign (P := P) a u hUX with ⟨hPos,_⟩ | ⟨hNeg,_⟩
      · rw [hPos] at hFound
        exact Or.inl hFound
      · rw [hNeg] at hFound
        exact Or.inr hFound
    obtain ⟨out,hOut,hEarlier⟩ := earlierWindowRayHit_lower pos neg hMember
    exact ⟨out,hOut,hEarlier.trans hTime⟩
  · have hPos := firstHalfWindowRayHit_steps P a p q 0 h hOrder
    have hNeg := firstHalfWindowRayHit_steps P a p q 1 h hOrder
    change (firstHalfWindowRayHit P a p q 0 tree).steps+(firstHalfWindowRayHit P a p q 1 tree).steps+16 ≤ _
    omega

end

end ConvexLean.PolygonVisibility.ParentJournal
