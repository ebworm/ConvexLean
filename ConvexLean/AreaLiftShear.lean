import ConvexLean.AreaSupport

/-! Lexicographically ordered lift projections can be made strictly
horizontal with one linear scan of adjacent gaps. Support values are
preserved by the inverse query transformation. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

private def adjacentGap : List Point → Counted ℝ
  | u :: v :: tail =>
    let rest := adjacentGap (v :: tail)
    let gap := v.1 - u.1
    ⟨if 0 < gap then min gap rest.out else rest.out, rest.steps + 10⟩
  | _ => ⟨1, 4⟩

private theorem adjacentGap_steps (xs : List Point) : (adjacentGap xs).steps ≤ 10 * xs.length + 4 := by
  induction xs with
  | nil => simp [adjacentGap]
  | cons u tail ih =>
    cases tail with
    | nil => simp [adjacentGap]
    | cons v tail =>
      simp only [List.length_cons] at ih
      simp only [adjacentGap, List.length_cons]
      omega

private theorem adjacentGap_spec (xs : List Point) (hSorted : xs.Pairwise fun u v => u.1 ≤ v.1) :
    0 < (adjacentGap xs).out ∧
      xs.Pairwise (fun u v => u.1 < v.1 → (adjacentGap xs).out ≤ v.1 - u.1) := by
  induction xs with
  | nil => simp [adjacentGap]
  | cons u tail ih =>
    cases tail with
    | nil => simp [adjacentGap]
    | cons v tail =>
      obtain ⟨hFirst, hRest⟩ := List.pairwise_cons.mp hSorted
      obtain ⟨hPos, hTail⟩ := ih hRest
      let old := (adjacentGap (v :: tail)).out
      let gap := (adjacentGap (u :: v :: tail)).out
      have hSplit : gap = if 0 < v.1 - u.1 then min (v.1 - u.1) old else old := rfl
      have hLower : 0 < gap := by
        rw [hSplit]
        split
        · exact lt_min (by assumption) hPos
        · exact hPos
      have hWeak : gap ≤ old := by
        rw [hSplit]
        split
        · exact min_le_right _ _
        · exact le_rfl
      refine ⟨hLower, List.pairwise_cons.mpr ⟨?_, hTail.imp (fun h hb => hWeak.trans (h hb))⟩⟩
      intro w hw hwX
      have hvw : v.1 ≤ w.1 := by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact le_rfl
        · exact (List.pairwise_cons.mp hRest).1 w hw
      by_cases huv : u.1 < v.1
      · change gap ≤ w.1 - u.1
        rw [hSplit, ite_eq_left (sub_pos.mpr huv)]
        exact (min_le_left _ _).trans (sub_le_sub_right hvw _)
      · have he : u.1 = v.1 := (hFirst v List.mem_cons_self).antisymm (le_of_not_gt huv)
        have hw' : w ∈ tail := by
          rcases List.mem_cons.mp hw with rfl | hm
          · exact (hwX.ne he).elim
          · exact hm
        have hwGap := (List.pairwise_cons.mp hTail).1 w hw' (he ▸ hwX)
        rw [he]
        exact hWeak.trans hwGap

private def verticalRadius : List Point → Counted ℝ
  | [] => ⟨0, 4⟩
  | p :: tail =>
    let r := verticalRadius tail
    ⟨max |p.2| r.out, r.steps + 8⟩

private theorem verticalRadius_spec (xs : List Point) :
    (∀ p ∈ xs, |p.2| ≤ (verticalRadius xs).out) ∧
    0 ≤ (verticalRadius xs).out ∧ (verticalRadius xs).steps = 8 * xs.length + 4 := by
  induction xs with
  | nil => simp [verticalRadius]
  | cons p tail ih =>
    refine ⟨?_, ih.2.1.trans (le_max_right _ _), ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_max_left _ _
      · exact (ih.1 q hq).trans (le_max_right _ _)
    · change (verticalRadius tail).steps + 8 = _
      rw [ih.2.2, List.length_cons, Nat.mul_succ]

def prepareProjectionShear (xs : List Point) : Counted ℝ :=
  let gap := adjacentGap xs
  let radius := verticalRadius xs
  ⟨gap.out / (4 * (radius.out + 1)), gap.steps + radius.steps + 8⟩

theorem prepareProjectionShear_steps (xs : List Point) :
    (prepareProjectionShear xs).steps ≤ 18 * xs.length + 16 := by
  have hGap := adjacentGap_steps xs
  have hRadius := (verticalRadius_spec xs).2.2
  change _ + _ + 8 ≤ _
  omega

def shearLift (k : ℝ) (v : Lift) : Lift := ((v.1.1 + k * v.1.2, v.1.2), v.2)

def unshearNormal (k : ℝ) (q : Point) : Point := (q.1, q.2 - k * q.1)

theorem shearLift_value (k : ℝ) (v : Lift) (q : Point) :
    value (unshearNormal k q) (shearLift k v) = value q v := by
  unfold value unshearNormal shearLift
  dsimp only
  ring

theorem prepareProjectionShear_strict (xs : List Point)
    (hLex : xs.Pairwise (fun u v => u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 < v.2)) :
    xs.Pairwise (fun u v => u.1 + (prepareProjectionShear xs).out * u.2 <
      v.1 + (prepareProjectionShear xs).out * v.2) := by
  let gap := (adjacentGap xs).out
  let r := (verticalRadius xs).out
  let k := (prepareProjectionShear xs).out
  obtain ⟨hg, hPair⟩ := adjacentGap_spec xs (hLex.imp fun h => h.elim le_of_lt (fun he => he.1.le))
  obtain ⟨hR, hr, _⟩ := verticalRadius_spec xs
  have hk : 0 < k := div_pos hg (mul_pos (by norm_num) (by linarith))
  have hScale : k * (r + 1) = gap / 4 := by
    change (gap / (4 * (r + 1))) * (r + 1) = gap / 4
    have hn : r + 1 ≠ 0 := by linarith
    field_simp [hn]
  have hSmall (u : Point) (hu : u ∈ xs) : |k * u.2| ≤ gap / 4 := by
    rw [abs_mul, abs_of_pos hk, ← hScale]
    exact mul_le_mul_of_nonneg_left ((hR u hu).trans (by linarith)) hk.le
  rw [List.pairwise_iff_getElem] at hLex hPair ⊢
  intro i j hi hj hij
  rcases hLex i j hi hj hij with h | ⟨hX, hY⟩
  · have hBound := hPair i j hi hj hij h
    have hU := (abs_le.mp (hSmall _ (List.getElem_mem hi))).2
    have hV := (abs_le.mp (hSmall _ (List.getElem_mem hj))).1
    change xs[i].1 + k * xs[i].2 < xs[j].1 + k * xs[j].2
    linarith only [hBound, hU, hV, hg]
  · change xs[i].1 + k * xs[i].2 < xs[j].1 + k * xs[j].2
    rw [hX]
    have hOrdered := mul_lt_mul_of_pos_left hY hk
    linarith only [hOrdered]

end ConvexLean.AreaEnvelope
