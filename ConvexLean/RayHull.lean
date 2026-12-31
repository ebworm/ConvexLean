import ConvexLean.RayOracle
import ConvexLean.Cost

/-! Right-to-left upper hull construction for the bridge preprocessing. -/
noncomputable section
namespace ConvexLean.RayHull

open RaySearch
variable {V : Type*} [LinearOrder V]

/-- The upper chain keeps nonincreasing successive slopes. Non-strict
    turns retain a tied earliest tangent contact. -/
def Downward (T : Terrain V) : List V → Prop
  | a :: b :: c :: rest =>
    slope (T.pt b) (T.pt c) ≤ slope (T.pt a) (T.pt b) ∧ Downward T (b :: c :: rest)
  | _ => True

theorem Downward.tail (T : Terrain V) {a : V} {xs : List V}
    (h : Downward T (a :: xs)) : Downward T xs := by
  cases xs with
  | nil => trivial
  | cons b bs =>
    cases bs with
    | nil => trivial
    | cons c cs => exact h.2

def trim (T : Terrain V) (z : V) : List V → Cost.Counted (List V)
  | a :: b :: rest =>
    if slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b) then
      let next := trim T z (b :: rest)
      ⟨next.out, next.steps + 16⟩
    else ⟨a :: b :: rest, 8⟩
  | xs => ⟨xs, 8⟩

theorem trim_sublist (T : Terrain V) (z : V) (xs : List V) : (trim T z xs).out.Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a xs ih =>
    cases xs with
    | nil => exact List.Sublist.refl _
    | cons b bs =>
      by_cases h : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · simpa only [trim, ite_eq_left h] using ih.cons a
      · simpa only [trim, ite_eq_right h] using List.Sublist.refl (a :: b :: bs)

theorem trim_amortized (T : Terrain V) (z : V) (xs : List V) :
    (trim T z xs).steps + 16 * (trim T z xs).out.length ≤ 16 * xs.length + 8 := by
  induction xs with
  | nil => simp [trim]
  | cons a xs ih =>
    cases xs with
    | nil => simp [trim]
    | cons b bs =>
      by_cases h : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · simp only [trim, ite_eq_left h, List.length_cons] at ⊢
        simp only [List.length_cons] at ih
        omega
      · simp [trim, h, Nat.add_comm]

theorem trim_downward (T : Terrain V) {z : V} {xs : List V}
    (hAfter : ∀ a ∈ xs, z < a)
    (hSorted : xs.Pairwise (· < ·)) (hDown : Downward T xs) :
    Downward T (z :: (trim T z xs).out) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b bs =>
      by_cases h : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · simpa only [trim, ite_eq_left h] using ih
          (fun v hv => hAfter v (List.mem_cons_of_mem _ hv)) hSorted.of_cons (Downward.tail T hDown)
      · simp only [trim, ite_eq_right h, Downward]
        refine ⟨?_, hDown⟩
        by_contra! hn
        have hza := T.x_strict (hAfter a (List.mem_cons_self ..))
        have hab := T.x_strict ((List.pairwise_cons.mp hSorted).1 b (List.mem_cons_self ..))
        exact h (slope_between hza hab hn).1

/-- A point below a secant cannot exceed the maximum endpoint intercept
    at any slope. -/
theorem intercept_strictly_dominated_of_below {z a b : Point}
    (hZA : z.1 < a.1) (hAB : a.1 < b.1) (hSlope : slope z a < slope z b) (lam : ℝ) :
    intercept lam a < max (intercept lam z) (intercept lam b) := by
  let u := (a.1 - z.1) / (b.1 - z.1)
  have hZB := hZA.trans hAB
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hZA.le) (sub_nonneg.mpr hZB.le)
  have hu1 : u ≤ 1 := (div_le_iff₀ (sub_pos.mpr hZB)).mpr (by linarith)
  have hu : u * (b.1 - z.1) = a.1 - z.1 := div_mul_cancel₀ _ (sub_pos.mpr hZB).ne'
  have hx : (1 - u) * z.1 + u * b.1 = a.1 := by linarith
  have hSum : (1 - u) + u = 1 := by ring
  have hY : a.2 < height z b a.1 := by
    have h := mul_lt_mul_of_pos_right hSlope (sub_pos.mpr hZA)
    rw [slope_mul_dx hZA.ne'] at h
    unfold height
    linarith
  have hFormula : intercept lam (a.1, height z b a.1) =
      (1 - u) * intercept lam z + u * intercept lam b := by
    unfold intercept
    change height z b a.1 - lam * a.1 =
      (1 - u) * (z.2 - lam * z.1) + u * (b.2 - lam * b.1)
    rw [← hx, height_affine z b z.1 b.1 (1 - u) u hSum, height_left, height_right hZB.ne']
    ring
  have hAvg := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (intercept lam z) (intercept lam b))
    (sub_nonneg.mpr hu1)) (mul_le_mul_of_nonneg_left (le_max_right (intercept lam z) (intercept lam b)) hu0)
  rw [← add_mul, hSum, one_mul, ← hFormula] at hAvg
  exact (sub_lt_sub_right hY _).trans_le hAvg

def Dominates (T : Terrain V) (xs : List V) (v : V) : Prop :=
  ∀ lam, ∃ w ∈ xs, intercept lam (T.pt v) ≤ intercept lam (T.pt w)

theorem trim_dominates (T : Terrain V) {z : V} {xs : List V}
    (hAfter : ∀ a ∈ xs, z < a) (hSorted : xs.Pairwise (· < ·)) :
    ∀ v ∈ xs, Dominates T (z :: (trim T z xs).out) v := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil =>
      intro v hv lam
      have he : v = a := List.mem_singleton.mp hv
      subst v
      exact ⟨a, by simp [trim], le_rfl⟩
    | cons b bs =>
      by_cases h : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · have hI := ih (fun v hv => hAfter v (List.mem_cons_of_mem _ hv)) hSorted.of_cons
        intro v hv lam
        rw [trim, ite_eq_left h]
        rcases List.mem_cons.mp hv with he | hv
        · subst v
          have hLeft := T.x_strict (hAfter a (List.mem_cons_self ..))
          have hRight := T.x_strict ((List.pairwise_cons.mp hSorted).1 b (List.mem_cons_self ..))
          have hc := (intercept_strictly_dominated_of_below hLeft hRight h lam).le
          rcases le_total (intercept lam (T.pt z)) (intercept lam (T.pt b)) with hZB | hBZ
          · rw [max_eq_right hZB] at hc
            obtain ⟨x, hx, hDom⟩ := hI b (List.mem_cons_self ..) lam
            exact ⟨x, hx, hc.trans hDom⟩
          · rw [max_eq_left hBZ] at hc
            exact ⟨z, List.mem_cons_self .., hc⟩
        · exact hI v hv lam
      · intro v hv lam
        exact ⟨v, by simpa [trim, h] using List.mem_cons_of_mem z hv, le_rfl⟩

/-- Maintain the upper hull as a stack while scanning right-to-left. -/
def build (T : Terrain V) : List V → Cost.Counted (List V)
  | [] => ⟨[], 4⟩
  | z :: rest =>
    let suffix := build T rest
    let trimmed := trim T z suffix.out
    ⟨z :: trimmed.out, suffix.steps + trimmed.steps + 12⟩

theorem build_sublist (T : Terrain V) (xs : List V) : (build T xs).out.Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons z rest ih => exact ((trim_sublist T z (build T rest).out).trans ih).cons_cons z

theorem build_steps_amortized (T : Terrain V) (xs : List V) :
    (build T xs).steps + 16 * (build T xs).out.length ≤ 36 * xs.length + 4 := by
  induction xs with
  | nil => simp [build]
  | cons z rest ih =>
    have hTrim := trim_amortized T z (build T rest).out
    simp only [build, List.length_cons]
    omega

theorem build_correct (T : Terrain V) {xs : List V} (hSorted : xs.Pairwise (· < ·)) :
    Downward T (build T xs).out ∧ ∀ v ∈ xs, Dominates T (build T xs).out v := by
  induction xs with
  | nil => simp [build, Downward]
  | cons z rest ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    obtain ⟨hDown, hDom⟩ := ih hTail
    let suffix := (build T rest).out
    have hSub := build_sublist T rest
    have hAfter : ∀ a ∈ suffix, z < a := fun a ha => hHead a (hSub.subset ha)
    have hSorted' := hTail.sublist hSub
    refine ⟨trim_downward T hAfter hSorted' hDown, ?_⟩
    intro v hv lam
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      exact ⟨z, List.mem_cons_self .., le_rfl⟩
    · obtain ⟨w, hw, hl⟩ := hDom v hv lam
      obtain ⟨x, hx, hr⟩ := trim_dominates T hAfter hSorted' w hw lam
      exact ⟨x, hx, hl.trans hr⟩

private theorem intercept_le_of_slope_le (T : Terrain V) {a b : V} (hab : a < b) {lam : ℝ}
    (h : lam ≤ slope (T.pt a) (T.pt b)) : intercept lam (T.pt a) ≤ intercept lam (T.pt b) :=
  le_of_not_gt (fun he => h.not_gt ((slope_lt_iff_intercept_lt (T.x_strict hab) lam).mpr he))

private theorem tail_intercept_le (T : Terrain V) {a b : V} {rest : List V} {lam : ℝ}
    (hSorted : (a :: b :: rest).Pairwise (· < ·)) (hDown : Downward T (a :: b :: rest))
    (hSlope : slope (T.pt a) (T.pt b) ≤ lam) :
    ∀ v ∈ a :: b :: rest, intercept lam (T.pt v) ≤ intercept lam (T.pt a) := by
  induction rest generalizing a b with
  | nil =>
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v; exact le_rfl
    · have h' := List.mem_singleton.mp h
      subst v
      exact (slope_le_iff_intercept_le (T.x_strict ((List.pairwise_cons.mp hSorted).1 b (by simp))) lam).mp hSlope
  | cons c cs ih =>
    intro v hv
    rcases List.mem_cons.mp hv with h | hv
    · subst v; exact le_rfl
    · have hFirst := (slope_le_iff_intercept_le
        (T.x_strict ((List.pairwise_cons.mp hSorted).1 b (by simp))) lam).mp hSlope
      exact (ih hSorted.of_cons (Downward.tail T hDown) (hDown.1.trans hSlope) v hv).trans hFirst

private theorem first_slope_ge (T : Terrain V) (pre : List V) (a b : V) (post : List V)
    (h : Downward T (pre ++ a :: b :: post)) :
    match pre with
    | [] => True
    | [u] => slope (T.pt a) (T.pt b) ≤ slope (T.pt u) (T.pt a)
    | u :: v :: _ => slope (T.pt a) (T.pt b) ≤ slope (T.pt u) (T.pt v) := by
  induction pre with
  | nil => trivial
  | cons u pre ih =>
    cases pre with
    | nil => exact h.1
    | cons v vs =>
      cases vs with
      | nil => exact (ih (Downward.tail T h)).trans h.1
      | cons w ws => exact (ih (Downward.tail T h)).trans h.1

/-- The line through any adjacent pair in the upper hull supports all its vertices. -/
theorem adjacent_supports (T : Terrain V) (pre : List V) (a b : V) (post : List V)
    (hSorted : (pre ++ a :: b :: post).Pairwise (· < ·))
    (hDown : Downward T (pre ++ a :: b :: post)) :
    ∀ v ∈ pre ++ a :: b :: post, intercept (slope (T.pt a) (T.pt b)) (T.pt v) ≤
      intercept (slope (T.pt a) (T.pt b)) (T.pt a) := by
  induction pre with
  | nil => exact tail_intercept_le T hSorted hDown le_rfl
  | cons u pre ih =>
    have hTail := ih hSorted.of_cons (Downward.tail T hDown)
    intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      cases pre with
      | nil =>
        exact intercept_le_of_slope_le T ((List.pairwise_cons.mp hSorted).1 a (by simp)) hDown.1
      | cons w ws =>
        have hSlope := first_slope_ge T (u :: w :: ws) a b post hDown
        have hBefore := intercept_le_of_slope_le T
          ((List.pairwise_cons.mp hSorted).1 w (by simp)) hSlope
        exact hBefore.trans (hTail w (by simp))
    · exact hTail v hv

private theorem trim_last (T : Terrain V) (z : V) (xs : List V) :
    (trim T z xs).out.getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      by_cases h : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · simpa only [trim, ite_eq_left h, List.getLast?_cons_cons] using ih
      · simp [trim, h]

theorem build_last (T : Terrain V) (xs : List V) :
    (build T xs).out.getLast? = xs.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [build, List.getLast?_cons, trim_last, ih]

theorem build_head (T : Terrain V) (xs : List V) :
    (build T xs).out.head? = xs.head? := by cases xs <;> rfl

def crossing (isLeft : V → Bool) : List V → Cost.Counted (Option (V × V))
  | u :: v :: rest =>
    if isLeft u && !isLeft v then ⟨some (u, v), 8⟩
    else
      let next := crossing isLeft (v :: rest)
      ⟨next.out, next.steps + 8⟩
  | _ => ⟨none, 4⟩

theorem crossing_steps (isLeft : V → Bool) (xs : List V) :
    (crossing isLeft xs).steps ≤ 8 * xs.length + 4 := by
  induction xs with
  | nil => simp [crossing]
  | cons u xs ih =>
    cases xs with
    | nil => simp [crossing]
    | cons v vs =>
      by_cases h : (isLeft u && !isLeft v) = true
      · simp [crossing, h]
        omega
      · simp only [crossing, ite_eq_right h, List.length_cons] at ⊢
        simp only [List.length_cons] at ih
        omega

theorem crossing_sound (isLeft : V → Bool) {xs : List V} {u v : V}
    (h : (crossing isLeft xs).out = some (u, v)) :
    isLeft u = true ∧ isLeft v = false ∧ ∃ pre post, xs = pre ++ u :: v :: post := by
  induction xs with
  | nil => simp [crossing] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [crossing] at h
    | cons b bs =>
      by_cases hNow : (isLeft a && !isLeft b) = true
      · have hPair : (a, b) = (u, v) := by simpa [crossing, hNow] using h
        obtain ⟨hU, hV⟩ := Prod.mk.inj hPair
        subst u v
        obtain ⟨hL, hR⟩ : isLeft a = true ∧ isLeft b = false := by simpa using hNow
        exact ⟨hL, hR, [], bs, rfl⟩
      · obtain ⟨hL, hR, pre, post, he⟩ := ih (by simpa [crossing, hNow] using h)
        exact ⟨hL, hR, a :: pre, post, congrArg (a :: ·) he⟩

theorem crossing_exists (isLeft : V → Bool) {xs : List V} {a b : V}
    (ha : xs.head? = some a) (hb : xs.getLast? = some b)
    (hLa : isLeft a = true) (hRb : isLeft b = false) :
    ∃ e, (crossing isLeft xs).out = some e := by
  induction xs generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    have ha' : x = a := by simpa using ha
    subst a
    cases xs with
    | nil =>
      have hb' : x = b := by simpa using hb
      subst b
      simp [hLa] at hRb
    | cons y ys =>
      by_cases h : isLeft y = true
      · obtain ⟨e, he⟩ := ih (a := y) rfl (by simpa using hb) h hRb
        exact ⟨e, by simpa [crossing, hLa, h] using he⟩
      · exact ⟨(x, y), by simp [crossing, hLa, h]⟩

private theorem endpoint_blocks {xs : List V} {L R : Finset V}
    (hSorted : xs.Pairwise (· < ·)) (hSet : xs.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hL : L.Nonempty) (hR : R.Nonempty) :
    ∃ a b, xs.head? = some a ∧ xs.getLast? = some b ∧ a ∈ L ∧ b ∈ R := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨r, hr⟩ := hR
  have hl' : l ∈ xs := List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inl hl))
  have hr' : r ∈ xs := List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inr hr))
  let a := xs.head (List.ne_nil_of_mem hl')
  let b := xs.getLast (List.ne_nil_of_mem hr')
  have hHead := List.head?_eq_some_head (List.ne_nil_of_mem hl')
  have hLast := List.getLast?_eq_some_getLast (List.ne_nil_of_mem hr')
  have hA : a ∈ L ∪ R := hSet ▸ List.mem_toFinset.mpr (List.head_mem (List.ne_nil_of_mem hl'))
  have hB : b ∈ L ∪ R := hSet ▸ List.mem_toFinset.mpr (List.getLast_mem (List.ne_nil_of_mem hr'))
  refine ⟨a, b, hHead, hLast, (Finset.mem_union.mp hA).resolve_right ?_,
    (Finset.mem_union.mp hB).resolve_left ?_⟩
  · intro haR
    have hLT := hSep l hl a haR
    obtain ⟨r', he⟩ := List.head?_eq_some_iff.mp hHead
    have hSorted' : (a :: r').Pairwise (· < ·) := he ▸ hSorted
    rw [he] at hl'
    rcases List.mem_cons.mp hl' with h | h
    · exact hLT.ne h
    · exact hLT.not_gt ((List.pairwise_cons.mp hSorted').1 l h)
  · intro hbL
    have hLT := hSep b hbL r hr
    obtain ⟨l', he⟩ := List.getLast?_eq_some_iff.mp hLast
    have hSorted' : (l' ++ [b]).Pairwise (· < ·) := he ▸ hSorted
    rw [he] at hr'
    rcases List.mem_append.mp hr' with h | h
    · exact hLT.not_gt ((List.pairwise_append.mp hSorted').2.2 r h b (by simp))
    · exact hLT.ne' (List.mem_singleton.mp h)

/-- The unique transition from the left child to the right child in the
    constructed upper hull supplies a supporting bridge slope. -/
def computeBridgeBy (T : Terrain V) (isLeft : V → Bool) (xs : List V) : Cost.Counted (Option ℝ) :=
  let hull := build T xs
  let edge := crossing isLeft hull.out
  ⟨edge.out.map (fun uv => slope (T.pt uv.1) (T.pt uv.2)),
    hull.steps + edge.steps + 12⟩

theorem computeBridgeBy_steps (T : Terrain V) (isLeft : V → Bool) (xs : List V) :
    (computeBridgeBy T isLeft xs).steps ≤ 44 * xs.length + 20 := by
  have hBuild := build_steps_amortized T xs
  have hScan := crossing_steps isLeft (build T xs).out
  have hLen := (build_sublist T xs).length_le
  simp only [computeBridgeBy]
  omega

theorem computeBridgeBy_correct (T : Terrain V) (L R : Finset V) (xs : List V) (isLeft : V → Bool)
    (hSorted : xs.Pairwise (· < ·)) (hSet : xs.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) (hSelect : ∀ x ∈ xs, isLeft x = true ↔ x ∈ L) :
    RayOracle.BridgeOK T L R (computeBridgeBy T isLeft xs).out := by
  let hull := (build T xs).out
  change RayOracle.BridgeOK T L R ((crossing isLeft hull).out.map
    (fun uv => slope (T.pt uv.1) (T.pt uv.2)))
  cases hCross : (crossing isLeft hull).out with
  | none =>
    change L = ∅ ∨ R = ∅
    rcases L.eq_empty_or_nonempty with hL | hL
    · exact Or.inl hL
    rcases R.eq_empty_or_nonempty with hR | hR
    · exact Or.inr hR
    obtain ⟨a, b, ha, hb, haL, hbR⟩ := endpoint_blocks hSorted hSet hSep hL hR
    have ha' : hull.head? = some a := (build_head T xs).trans ha
    have hb' : hull.getLast? = some b := (build_last T xs).trans hb
    have haMem : a ∈ xs := List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inl haL))
    have hbMem : b ∈ xs := List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inr hbR))
    have hLeft : isLeft a = true := (hSelect a haMem).mpr haL
    have hRight : isLeft b = false := Bool.eq_false_iff.mpr (fun hbL => (lt_irrefl _)
      (hSep b ((hSelect b hbMem).mp hbL) b hbR))
    obtain ⟨edge, he⟩ := crossing_exists isLeft ha' hb' hLeft hRight
    rw [hCross] at he
    contradiction
  | some edge =>
    obtain ⟨u, v⟩ := edge
    obtain ⟨huL, hvL, pre, post, hHull⟩ := crossing_sound isLeft hCross
    have huHull : u ∈ hull := by rw [hHull]; simp
    have hu : u ∈ L := (hSelect u ((build_sublist T xs).subset huHull)).mp huL
    have hvHull : v ∈ hull := by rw [hHull]; simp
    have hvOriginal : v ∈ xs := (build_sublist T xs).subset hvHull
    have hvNot : v ∉ L := fun hVL => Bool.noConfusion (hvL.symm.trans ((hSelect v hvOriginal).mpr hVL))
    have hv : v ∈ R := (Finset.mem_union.mp (hSet ▸ List.mem_toFinset.mpr hvOriginal)).resolve_left hvNot
    let lam := slope (T.pt u) (T.pt v)
    have hTie : intercept lam (T.pt u) = intercept lam (T.pt v) := by
      have h := slope_mul_dx (a := T.pt u) (b := T.pt v) (T.x_strict (hSep u hu v hv)).ne'
      change lam * ((T.pt v).1 - (T.pt u).1) = (T.pt v).2 - (T.pt u).2 at h
      unfold intercept
      linear_combination h
    obtain ⟨hDown, hDom⟩ := build_correct T hSorted
    have hHullOrd := hSorted.sublist (build_sublist T xs)
    have hAll : ∀ j ∈ xs, intercept lam (T.pt j) ≤ intercept lam (T.pt u) := by
      intro j hj
      obtain ⟨w, hw, hW⟩ := hDom j hj lam
      have hSupp := adjacent_supports T pre u v post (hHull ▸ hHullOrd) (hHull ▸ hDown)
      exact hW.trans (hSupp w (hHull ▸ hw))
    refine ⟨u, v, ⟨hu, ?_⟩, ⟨hv, ?_⟩, hTie⟩
    · intro w hw
      apply hAll w
      exact List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inl hw))
    · intro w hw
      exact (hAll w (List.mem_toFinset.mp (hSet.symm ▸ Finset.mem_union.mpr (Or.inr hw)))).trans_eq hTie

def computeBridge (T : Terrain V) (L : Finset V) (xs : List V) : Cost.Counted (Option ℝ) :=
  computeBridgeBy T (fun z => decide (z ∈ L)) xs

theorem computeBridge_steps (T : Terrain V) (L : Finset V) (xs : List V) :
    (computeBridge T L xs).steps ≤ 44 * xs.length + 20 := computeBridgeBy_steps _ _ _

theorem computeBridge_correct (T : Terrain V) (L R : Finset V) (xs : List V)
    (hSorted : xs.Pairwise (· < ·)) (hSet : xs.toFinset = L ∪ R)
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) :
    RayOracle.BridgeOK T L R (computeBridge T L xs).out :=
  computeBridgeBy_correct T L R xs _ hSorted hSet hSep (by intros; simp)

end ConvexLean.RayHull

