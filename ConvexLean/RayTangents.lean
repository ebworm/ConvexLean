import ConvexLean.RayHull

/-! The first surviving upper-hull vertex is the earliest slope maximum.
    Strict domination of popped vertices covers collinear contacts. -/
noncomputable section
namespace ConvexLean.RayTangents

open RaySearch RayHull
variable {V : Type*} [LinearOrder V]

private theorem trim_strict (T : Terrain V) {z : V} {xs : List V}
    (hAfter : ∀ a ∈ xs, z < a) (hSorted : xs.Pairwise (· < ·)) :
    ∀ v ∈ xs, v ∉ z :: (trim T z xs).out → ∀ lam,
      ∃ w ∈ z :: (trim T z xs).out, intercept lam (T.pt v) < intercept lam (T.pt w) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp [trim]
    | cons b bs =>
      by_cases h : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · simp only [trim, ite_eq_left h]
        intro v hv hPop lam
        have hLater : ∀ w ∈ b :: bs, z < w := fun w hw => hAfter w (List.mem_cons_of_mem _ hw)
        rcases List.mem_cons.mp hv with he | hv
        · subst v
          have hZA := T.x_strict (hAfter a (by simp))
          have hAB := T.x_strict ((List.pairwise_cons.mp hSorted).1 b (by simp))
          have hStrict := intercept_strictly_dominated_of_below hZA hAB h lam
          rcases le_total (intercept lam (T.pt z)) (intercept lam (T.pt b)) with h₁ | h₂
          · rw [max_eq_right h₁] at hStrict
            obtain ⟨w, hw, hLe⟩ := trim_dominates T hLater hSorted.of_cons b (by simp) lam
            exact ⟨w, hw, hStrict.trans_le hLe⟩
          · rw [max_eq_left h₂] at hStrict
            exact ⟨z, by simp, hStrict⟩
        · exact ih hLater hSorted.of_cons v hv hPop lam
      · intro v hv hPop
        exact (hPop (by simpa only [trim, ite_eq_right h] using List.mem_cons_of_mem z hv)).elim

theorem build_strict (T : Terrain V) {xs : List V} (hSorted : xs.Pairwise (· < ·)) :
    ∀ v ∈ xs, v ∉ (build T xs).out → ∀ lam,
      ∃ w ∈ (build T xs).out, intercept lam (T.pt v) < intercept lam (T.pt w) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    let suffix := (build T xs).out
    have hAfter : ∀ a ∈ suffix, z < a := fun a ha => (List.pairwise_cons.mp hSorted).1 a
      ((build_sublist T xs).subset ha)
    have hSuffix := hSorted.of_cons.sublist (build_sublist T xs)
    intro v hv hPop lam
    change v ∉ z :: (trim T z suffix).out at hPop
    change ∃ w ∈ z :: (trim T z suffix).out, _
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      exact (hPop (by simp)).elim
    by_cases h : v ∈ suffix
    · exact trim_strict T hAfter hSuffix v h hPop lam
    · obtain ⟨w, hw, hStrict⟩ := ih hSorted.of_cons v hv h lam
      obtain ⟨a, ha, hLe⟩ := trim_dominates T hAfter hSuffix w hw lam
      exact ⟨a, ha, hStrict.trans_le hLe⟩

theorem first_contact (T : Terrain V) {z : V} {xs : List V} {m : V}
    (hSorted : (z :: xs).Pairwise (· < ·))
    (hFirst : (trim T z (build T xs).out).out.head? = some m) :
    EarliestSlopeMaximum T z xs.toFinset m := by
  obtain ⟨tail, hTail⟩ := List.head?_eq_some_iff.mp hFirst
  have hHull : (build T (z :: xs)).out = z :: m :: tail := by
    change z :: (trim T z (build T xs).out).out = _
    rw [hTail]
  have hm : m ∈ xs := ((trim_sublist T z (build T xs).out).trans (build_sublist T xs)).subset
    (hTail.symm ▸ (show m ∈ m :: tail from List.mem_cons_self))
  have hAfter := (List.pairwise_cons.mp hSorted).1 m hm
  let lam := slope (T.pt z) (T.pt m)
  obtain ⟨hDown, hDom⟩ := build_correct T hSorted
  have hOrd := hSorted.sublist (build_sublist T (z :: xs))
  have hSupp : ∀ w ∈ (build T (z :: xs)).out, intercept lam (T.pt w) ≤ intercept lam (T.pt z) := by
    rw [hHull]
    exact adjacent_supports T [] z m tail (hHull ▸ hOrd) (hHull ▸ hDown)
  refine ⟨List.mem_toFinset.mpr hm, hAfter, ?_, ?_⟩
  · intro a ha hza
    obtain ⟨w, hw, hLe⟩ := hDom a (List.mem_cons_of_mem _ (List.mem_toFinset.mp ha)) lam
    exact (slope_le_iff_intercept_le (T.x_strict hza) lam).mpr (hLe.trans (hSupp w hw))
  · intro a ha hza hTie
    have hMem : a ∈ z :: xs := List.mem_cons_of_mem _ (List.mem_toFinset.mp ha)
    have haHull : a ∈ (build T (z :: xs)).out := by
      by_contra hn
      obtain ⟨w, hw, hlt⟩ := build_strict T hSorted a hMem hn lam
      exact ((slope_lt_iff_intercept_lt (T.x_strict hza) lam).mpr (hlt.trans_le (hSupp w hw))).ne hTie
    rw [hHull] at haHull
    rcases List.mem_cons.mp haHull with he | haHull
    · exact (hza.ne' he).elim
    rcases List.mem_cons.mp haHull with he | haHull
    · exact he.ge
    · rw [hHull] at hOrd
      exact ((List.pairwise_cons.mp hOrd.of_cons).1 a haHull).le

structure Scan (V : Type*) where
  hull : List V
  contacts : List (V × Option V)

def scan (T : Terrain V) : List V → Cost.Counted (Scan V)
  | [] => ⟨⟨[], []⟩, 4⟩
  | z :: rest =>
    let suffix := scan T rest
    let trimmed := trim T z suffix.out.hull
    ⟨⟨z :: trimmed.out, (z, trimmed.out.head?) :: suffix.out.contacts⟩,
      suffix.steps + trimmed.steps + 20⟩

theorem scan_hull (T : Terrain V) (xs : List V) : (scan T xs).out.hull = (build T xs).out := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [scan, build, ih]

theorem scan_steps_amortized (T : Terrain V) (xs : List V) :
    (scan T xs).steps + 16 * (scan T xs).out.hull.length ≤ 44 * xs.length + 4 := by
  induction xs with
  | nil => simp [scan]
  | cons z xs ih =>
    have hTrim := trim_amortized T z (scan T xs).out.hull
    simp only [scan, List.length_cons]
    omega

def Correct (T : Terrain V) : List V → List (V × Option V) → Prop
  | [], [] => True
  | z :: xs, (p, answer) :: cs => p = z ∧
    (match answer with
      | none => xs = []
      | some m => EarliestSlopeMaximum T z xs.toFinset m) ∧ Correct T xs cs
  | _, _ => False

theorem scan_correct (T : Terrain V) {xs : List V} (hs : xs.Pairwise (· < ·)) :
    Correct T xs (scan T xs).out.contacts := by
  induction xs with
  | nil => trivial
  | cons z xs ih =>
    let trimmed := (trim T z (scan T xs).out.hull).out
    change z = z ∧ (match trimmed.head? with
      | none => xs = []
      | some m => EarliestSlopeMaximum T z xs.toFinset m) ∧ Correct T xs (scan T xs).out.contacts
    refine ⟨rfl, ?_, ih hs.of_cons⟩
    cases hContact : trimmed.head? with
    | none =>
      have hEmpty := List.head?_eq_none_iff.mp hContact
      have h := RayHull.build_last T (z :: xs)
      change (z :: (trim T z (build T xs).out).out).getLast? = (z :: xs).getLast? at h
      change (trim T z (scan T xs).out.hull).out = [] at hEmpty
      rw [scan_hull] at hEmpty
      rw [hEmpty] at h
      cases xs with
      | nil => rfl
      | cons a as =>
        have hLast := List.getLast?_eq_some_getLast (l := a :: as) (by simp)
        let t := (a :: as).getLast (by simp)
        have he : z = t := by simpa [hLast] using h
        have hm : t ∈ a :: as := List.getLast_mem (by simp)
        exact (((List.pairwise_cons.mp hs).1 t hm).ne he).elim
    | some m =>
      apply first_contact T hs
      change (trim T z (scan T xs).out.hull).out.head? = some m at hContact
      rwa [scan_hull] at hContact

end ConvexLean.RayTangents
