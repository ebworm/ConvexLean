import ConvexLean.PolygonFunnelRaySector

/-! A counted successor lookup finds the first child-window intersection
when the query interval lies within one horizontal sector. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open BalancedStatus (Balanced size)
open Cost (Counted)
open MeetingTree (Tree)

noncomputable section

variable {n : ℕ} {P : Input n}

private def endpointRayKey (a x : Point) : RayDirectionKey :=
  toLex ((if a.1 < x.1 then 0 else 1),((slope a x : WithBot ℝ) : WithTop (WithBot ℝ)))

private theorem same_half_iff_positive_product {x y : ℝ} (hX : x ≠ 0) (hY : y ≠ 0) :
    (if 0 < x then (0 : ℕ) else 1) = (if 0 < y then 0 else 1) ↔ 0 < x*y := by
  rcases lt_or_gt_of_ne hX with hx | hx <;> rcases lt_or_gt_of_ne hY with hy | hy
  · simp [hx.not_gt,hy.not_gt,mul_pos_of_neg_of_neg hx hy]
  · simp [hx.not_gt,hy,(mul_neg_of_neg_of_pos hx hy).not_gt]
  · simp [hx,hy.not_gt,(mul_neg_of_pos_of_neg hx hy).not_gt]
  · simp [hx,hy,mul_pos hx hy]

private theorem bracket_key_sector {a v : Fin n} {p q : Point} (hPX : p.1 ≠ (P.pt a).1)
    (hQX : q.1 ≠ (P.pt a).1) (hVX : (P.pt a).1 ≠ (P.pt v).1)
    (hPQ : 0 < (p.1-(P.pt a).1)*(q.1-(P.pt a).1)) :
    endpointRayKey (P.pt a) p < childRayKey P a v ∧ childRayKey P a v < endpointRayKey (P.pt a) q ↔
      0 < ((P.pt a).1-(P.pt v).1)*(p.1-(P.pt a).1) ∧
        slope (P.pt a) p < slope (P.pt v) (P.pt a) ∧ slope (P.pt v) (P.pt a) < slope (P.pt a) q := by
  let startHalf := if (P.pt a).1 < p.1 then (0 : ℕ) else 1
  let endHalf := if (P.pt a).1 < q.1 then (0 : ℕ) else 1
  let childHalf := Directions.half P (v,a)
  have hHalf : startHalf = endHalf := by
    have h := (same_half_iff_positive_product (sub_ne_zero.mpr hPX) (sub_ne_zero.mpr hQX)).mpr hPQ
    simpa only [startHalf,endHalf,sub_pos] using h
  have hChild : childHalf = startHalf ↔ 0 < ((P.pt a).1-(P.pt v).1)*(p.1-(P.pt a).1) := by
    simpa only [childHalf,startHalf,Directions.half,sub_pos] using
      (same_half_iff_positive_product (sub_ne_zero.mpr hVX) (sub_ne_zero.mpr hPX))
  change toLex (startHalf,_) < toLex (childHalf,_) ∧ toLex (childHalf,_) < toLex (endHalf,_) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex,WithTop.coe_lt_coe,WithBot.coe_lt_coe,← hHalf,← hChild]
  constructor
  · rintro ⟨hBefore,hAfter⟩
    have hEqual : childHalf = startHalf := le_antisymm
      (hAfter.elim le_of_lt fun h => h.1.le) (hBefore.elim le_of_lt fun h => h.1.le)
    rcases hBefore with h | hFirst
    · exact (h.ne hEqual.symm).elim
    rcases hAfter with h | hLast
    · exact (h.ne hEqual).elim
    exact ⟨hEqual,hFirst.2,hLast.2⟩
  · rintro ⟨he,hBefore,hAfter⟩
    exact ⟨Or.inr ⟨he.symm,hBefore⟩,Or.inr ⟨he,hAfter⟩⟩

private theorem ray_hit_inside_sector {v a p q : Point} {t s : ℝ}
    (hPQ : 0 < (p.1-a.1)*(q.1-a.1)) (hT : t ∈ Set.Ioo (0 : ℝ) 1) (hS : 0 < s)
    (hPoint : sideParameterPoint p q t = outwardRay v a s) :
    0 < (a.1-v.1)*(p.1-a.1) := by
  have hCoordinate := congrArg Prod.fst hPoint
  change (1-t)*p.1+t*q.1 = a.1+s*(a.1-v.1) at hCoordinate
  have hFactor : (1-t)*(p.1-a.1)+t*(q.1-a.1) = s*(a.1-v.1) := by linear_combination hCoordinate
  rcases mul_pos_iff.mp hPQ with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · have hSide := add_pos (mul_pos (sub_pos.mpr hT.2) hp) (mul_pos hT.1 hq)
    rw [hFactor] at hSide
    exact mul_pos (pos_of_mul_pos_right hSide hS.le) hp
  · have hSide := add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hT.2) hp) (mul_neg_of_pos_of_neg hT.1 hq)
    rw [hFactor] at hSide
    exact mul_pos_of_neg_of_neg (neg_of_mul_neg_right hSide hS.le) hp

private theorem ray_key_interval_exact {a v : Fin n} {p q : Point} (hVX : (P.pt a).1 ≠ (P.pt v).1)
    (hPQ : 0 < (p.1-(P.pt a).1)*(q.1-(P.pt a).1)) (hIncreasing : slope (P.pt a) p < slope (P.pt a) q) :
    (∃ t s, (raySideIntersection (P.pt v) (P.pt a) p q).out = some (t,s)) ↔
      endpointRayKey (P.pt a) p < childRayKey P a v ∧ childRayKey P a v < endpointRayKey (P.pt a) q := by
  have hPX : p.1 ≠ (P.pt a).1 := by intro h; simp [h] at hPQ
  have hQX : q.1 ≠ (P.pt a).1 := by intro h; simp [h] at hPQ
  rw [bracket_key_sector hPX hQX hVX hPQ]
  constructor
  · rintro ⟨t,s,hRun⟩
    obtain ⟨hT,hS,hRay,_⟩ := (raySideIntersection_exact hVX).mp hRun
    have hP := ray_hit_inside_sector hPQ hT hS hRay
    have hQ : 0 < ((P.pt a).1-(P.pt v).1)*(q.1-(P.pt a).1) := by
      rcases mul_pos_iff.mp hP with ⟨hv,hp⟩ | ⟨hv,hp⟩ <;>
        rcases mul_pos_iff.mp hPQ with ⟨hp',hq⟩ | ⟨hp',hq⟩
      · exact mul_pos hv hq
      · exact (hp.not_gt hp').elim
      · exact (hp'.not_gt hp).elim
      · exact mul_pos_of_neg_of_neg hv hq
    exact ⟨hP,(raySideIntersection_exists_iff_slopes hP hQ hIncreasing).mp ⟨t,s,hRun⟩⟩
  · rintro ⟨hP,hSlope₁,hSlope₂⟩
    have hQ : 0 < ((P.pt a).1-(P.pt v).1)*(q.1-(P.pt a).1) := by
      rcases mul_pos_iff.mp hP with ⟨hv,hp⟩ | ⟨hv,hp⟩ <;>
        rcases mul_pos_iff.mp hPQ with ⟨hp',hq⟩ | ⟨hp',hq⟩
      · exact mul_pos hv hq
      · exact (hp.not_gt hp').elim
      · exact (hp'.not_gt hp).elim
      · exact mul_pos_of_neg_of_neg hv hq
    exact (raySideIntersection_exists_iff_slopes hP hQ hIncreasing).mpr ⟨hSlope₁,hSlope₂⟩

private theorem find_le_of_ordered {α β : Type} [LinearOrder β] (key : α → β) (limit : β)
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

structure SectorRayHit (n : ℕ) where
  target : Fin n
  sideParameter : ℝ
  rayParameter : ℝ

def firstSectorRayHit (P : Input n) (a : Fin n) (p q : Point) (tree : Tree n) :
    Counted (Option (SectorRayHit n)) :=
  let next := firstChildRayAfter P a (endpointRayKey (P.pt a) p) tree
  match next.out with
  | none => ⟨none,next.steps+16⟩
  | some v =>
    let hit := raySideIntersection (P.pt v) (P.pt a) p q
    ⟨hit.out.map (fun pair => ⟨v,pair.1,pair.2⟩),next.steps+hit.steps+16⟩

theorem firstSectorRayHit_steps (P : Input n) (a : Fin n) (p q : Point) {tree : Tree n}
    (h : Balanced P tree) (hOrder : RayChildrenOrdered P a tree) :
    (firstSectorRayHit P a p q tree).steps ≤ 176*(size tree).log2+176 := by
  have hSearch := (firstChildRayAfter_verified h hOrder (endpointRayKey (P.pt a) p)).2
  simp only [firstSectorRayHit]
  split
  · dsimp only
    omega
  · rename_i v _
    have hIntersect := raySideIntersection_steps (P.pt v) (P.pt a) p q
    dsimp only
    omega

/-- The first returned hit has least direction key among all hits on
the query interval, and `none` is returned exactly when there is no hit. -/
theorem firstSectorRayHit_verified {a : Fin n} {p q : Point} {tree : Tree n}
    (h : Balanced P tree) (hOrder : RayChildrenOrdered P a tree)
    (hX : Function.Injective fun v => (P.pt v).1) (hNoSelf : a ∉ tree.lines)
    (hPQ : 0 < (p.1-(P.pt a).1)*(q.1-(P.pt a).1)) (hIncreasing : slope (P.pt a) p < slope (P.pt a) q) :
    match (firstSectorRayHit P a p q tree).out with
    | none => ∀ u ∈ tree.lines, (raySideIntersection (P.pt u) (P.pt a) p q).out = none
    | some hit =>
      hit.target ∈ tree.lines ∧
      (raySideIntersection (P.pt hit.target) (P.pt a) p q).out = some (hit.sideParameter,hit.rayParameter) ∧
      ∀ u ∈ tree.lines, ∀ t s,
        (raySideIntersection (P.pt u) (P.pt a) p q).out = some (t,s) →
          childRayKey P a hit.target ≤ childRayKey P a u := by
  let lower := endpointRayKey (P.pt a) p
  let upper := endpointRayKey (P.pt a) q
  let next := firstChildRayAfter P a lower tree
  have hFind : next.out = tree.lines.find? (fun u => decide (lower < childRayKey P a u)) :=
    (firstChildRayAfter_verified h hOrder lower).1
  have hExact (u : Fin n) (hu : u ∈ tree.lines) :
      (∃ t s, (raySideIntersection (P.pt u) (P.pt a) p q).out = some (t,s)) ↔
        lower < childRayKey P a u ∧ childRayKey P a u < upper :=
    ray_key_interval_exact (fun he => hNoSelf (hX he ▸ hu)) hPQ hIncreasing
  have hCriteria : (firstSectorRayHit P a p q tree).out = next.out.bind (fun v =>
      (raySideIntersection (P.pt v) (P.pt a) p q).out.map (fun pair => ⟨v,pair.1,pair.2⟩)) := by
    cases hNext : (firstChildRayAfter P a (endpointRayKey (P.pt a) p) tree).out <;>
      simp [firstSectorRayHit,next,lower,hNext]
  rw [hCriteria]
  cases hNext : next.out with
  | none =>
    intro u hu
    cases hRun : (raySideIntersection (P.pt u) (P.pt a) p q).out with
    | none => rfl
    | some pair =>
      obtain ⟨ht,_⟩ := (hExact u hu).mp ⟨pair.1,pair.2,by simpa using hRun⟩
      exact ((List.find?_eq_none.mp (hFind.symm.trans hNext) u hu) (decide_eq_true ht)).elim
  | some v =>
    obtain ⟨hv,hvAfter,hMinimal⟩ := find_le_of_ordered (childRayKey P a) lower hOrder (hFind.symm.trans hNext)
    cases hRun : (raySideIntersection (P.pt v) (P.pt a) p q).out with
    | none =>
      simp only [Option.bind_some,hRun,Option.map_none]
      intro u hu
      cases hCheck : (raySideIntersection (P.pt u) (P.pt a) p q).out with
      | none => rfl
      | some pair =>
        obtain ⟨huAfter,huBefore⟩ := (hExact u hu).mp ⟨pair.1,pair.2,by simpa using hCheck⟩
        obtain ⟨t,s,hts⟩ := (hExact v hv).mpr ⟨hvAfter,(hMinimal u hu huAfter).trans_lt huBefore⟩
        rw [hRun] at hts
        cases hts
    | some pair =>
      simp only [Option.bind_some,hRun,Option.map_some]
      exact ⟨hv,by simpa using hRun,fun u hu t s hs => hMinimal u hu ((hExact u hu).mp ⟨t,s,hs⟩).1⟩

end

end ConvexLean.PolygonVisibility.ParentJournal
