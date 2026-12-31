import ConvexLean.RayHull
import ConvexLean.EmptyTriangleDualRanks

/-! The initial horizon stops, obtained by retaining every suffix tangent
    during one right-to-left hull construction. -/
namespace ConvexLean.EmptyTriangleDualHorizon

open Cost (Counted)
open RaySearch (Terrain intercept slope_le_iff_intercept_le)

variable {V : Type*} [LinearOrder V]

abbrev Contacts (V : Type*) := List (V × Option V)

noncomputable def suffixContacts (T : Terrain V) : List V → Counted (List V × Contacts V)
  | [] => ⟨([],[]),4⟩
  | z::rest =>
    let suffix := suffixContacts T rest
    let trimmed := RayHull.trim T z suffix.out.1
    ⟨(z::trimmed.out,(z,trimmed.out.head?)::suffix.out.2),suffix.steps+trimmed.steps+28⟩

theorem suffixContacts_hull (T : Terrain V) (xs : List V) :
    (suffixContacts T xs).out.1 = (RayHull.build T xs).out := by
  induction xs with
  | nil => rfl
  | cons z rest ih => simp only [suffixContacts,RayHull.build,ih]

theorem suffixContacts_rate (T : Terrain V) (xs : List V) :
    (suffixContacts T xs).steps + 16*(suffixContacts T xs).out.1.length ≤ 52*xs.length+4 := by
  induction xs with
  | nil => simp [suffixContacts]
  | cons z rest ih =>
    let suffix := suffixContacts T rest
    let trimmed := RayHull.trim T z suffix.out.1
    have hTrim := RayHull.trim_amortized T z suffix.out.1
    change trimmed.steps+16*trimmed.out.length ≤ _ at hTrim
    change suffix.steps+16*suffix.out.1.length ≤ _ at ih
    change suffix.steps+trimmed.steps+28+16*(z::trimmed.out).length ≤ _
    simp only [List.length_cons]
    omega

inductive ContactsValid (T : Terrain V) : List V → Contacts V → Prop where
  | nil : ContactsValid T [] []
  | stop {z rest tail} : rest = [] → ContactsValid T rest tail → ContactsValid T (z::rest) ((z,none)::tail)
  | hit {z rest tail b} : b ∈ rest →
      (∀ v ∈ rest, slope (T.pt z) (T.pt v) ≤ slope (T.pt z) (T.pt b)) →
      ContactsValid T rest tail → ContactsValid T (z::rest) ((z,some b)::tail)

private theorem trim_empty {T : Terrain V} {z : V} {xs : List V} (h : (RayHull.trim T z xs).out = []) : xs = [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [RayHull.trim] at h
    | cons b rest =>
      by_cases hLt : slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)
      · exact (List.cons_ne_nil _ _ (ih (by simpa [RayHull.trim,hLt] using h))).elim
      · simp [RayHull.trim,hLt] at h

private theorem build_empty {T : Terrain V} {xs : List V} (h : (RayHull.build T xs).out = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a rest => simp [RayHull.build] at h

theorem suffixContacts_correct (T : Terrain V) (xs : List V) (hSorted : xs.Pairwise (· < ·)) :
    ContactsValid T xs (suffixContacts T xs).out.2 := by
  induction xs with
  | nil => exact ContactsValid.nil
  | cons z rest ih =>
    obtain ⟨hZ,hRest⟩ := List.pairwise_cons.mp hSorted
    let hull := (RayHull.build T rest).out
    let trimmed := (RayHull.trim T z hull).out
    have hSub : trimmed.Sublist rest := (RayHull.trim_sublist T z hull).trans (RayHull.build_sublist T rest)
    have hBuild : (RayHull.build T (z::rest)).out = z::trimmed := rfl
    rw [show (suffixContacts T (z::rest)).out.2 = (z,trimmed.head?)::(suffixContacts T rest).out.2 by
      simp only [suffixContacts,suffixContacts_hull,hull,trimmed]]
    cases hTrim : trimmed with
    | nil => exact ContactsValid.stop (build_empty (trim_empty hTrim)) (ih hRest)
    | cons b tail =>
      have hb : b ∈ rest := hSub.subset (by simp [hTrim])
      refine ContactsValid.hit hb ?_ (ih hRest)
      intro v hv
      obtain ⟨hDown,hDominates⟩ := RayHull.build_correct T hSorted
      have hSorted' : (z::b::tail).Pairwise (· < ·) := hSorted.sublist
        (by simpa [hTrim] using hSub.cons_cons z)
      have hDown' : RayHull.Downward T (z::b::tail) := by simpa [hBuild,hTrim] using hDown
      let lam := slope (T.pt z) (T.pt b)
      obtain ⟨w,hw,hDom⟩ := hDominates v (List.mem_cons_of_mem _ hv) lam
      have hw' : w ∈ z::b::tail := by simpa [hBuild,hTrim] using hw
      have hSupport := RayHull.adjacent_supports T [] z b tail hSorted' hDown' w hw'
      exact (slope_le_iff_intercept_le (T.x_strict (hZ v hv)) lam).mpr (hDom.trans hSupport)

private def trimBy (rises : V → V → V → Bool) (z : V) : List V → Counted (List V)
  | a::b::rest =>
    if rises z a b then
      let next := trimBy rises z (b::rest)
      ⟨next.out,next.steps+16⟩
    else ⟨a::b::rest,8⟩
  | xs => ⟨xs,8⟩

def suffixContactsBy (rises : V → V → V → Bool) : List V → Counted (List V × Contacts V)
  | [] => ⟨([],[]),4⟩
  | z::rest =>
    let suffix := suffixContactsBy rises rest
    let trimmed := trimBy rises z suffix.out.1
    ⟨(z::trimmed.out,(z,trimmed.out.head?)::suffix.out.2),suffix.steps+trimmed.steps+28⟩

private theorem trimBy_eq (T : Terrain V) (rises : V → V → V → Bool)
    (hCompare : ∀ z a b, z < a → z < b → (rises z a b = true ↔ slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)))
    (z : V) (xs : List V) (hAfter : ∀ a ∈ xs, z < a) : trimBy rises z xs = RayHull.trim T z xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      have hCmp := hCompare z a b (hAfter a List.mem_cons_self) (hAfter b (by simp))
      cases ht : rises z a b with
      | false => simp [trimBy,RayHull.trim,ht,← hCmp]
      | true =>
        have hTail := ih (fun v hv => hAfter v (List.mem_cons_of_mem _ hv))
        simp [trimBy,RayHull.trim,ht,← hCmp,hTail]

theorem suffixContactsBy_eq (T : Terrain V) (rises : V → V → V → Bool)
    (hCompare : ∀ z a b, z < a → z < b → (rises z a b = true ↔ slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)))
    (xs : List V) (hSorted : xs.Pairwise (· < ·)) : suffixContactsBy rises xs = suffixContacts T xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨hAfter,hRest⟩ := List.pairwise_cons.mp hSorted
    have hMem (v : V) (hv : v ∈ (suffixContacts T rest).out.1) : a < v := by
      rw [suffixContacts_hull] at hv
      exact hAfter v ((RayHull.build_sublist T rest).subset hv)
    simp only [suffixContacts,suffixContactsBy,ih hRest,trimBy_eq T rises hCompare a _ hMem]

theorem suffixContactsBy_verified (T : Terrain V) (rises : V → V → V → Bool)
    (hCompare : ∀ z a b, z < a → z < b → (rises z a b = true ↔ slope (T.pt z) (T.pt a) < slope (T.pt z) (T.pt b)))
    (xs : List V) (hSorted : xs.Pairwise (· < ·)) :
    ContactsValid T xs (suffixContactsBy rises xs).out.2 ∧ (suffixContactsBy rises xs).steps ≤ 52*xs.length+4 := by
  rw [suffixContactsBy_eq T rises hCompare xs hSorted]
  exact ⟨suffixContacts_correct T xs hSorted,(Nat.le_add_right _ _).trans (suffixContacts_rate T xs)⟩

/-- The stop of each suffix line is the earliest dual crossing with a
    line present in that suffix. -/
inductive MinimumStops (points : V → Point) : List V → Contacts V → Prop where
  | nil : MinimumStops points [] []
  | stop {z rest tail} : rest = [] → MinimumStops points rest tail → MinimumStops points (z::rest) ((z,none)::tail)
  | hit {z rest tail b} : b ∈ rest →
      (∀ v ∈ rest, slope (points z) (points b) ≤ slope (points z) (points v)) →
      MinimumStops points rest tail → MinimumStops points (z::rest) ((z,some b)::tail)

private theorem contacts_minimum {T : Terrain V} {points : V → Point} {xs : List V} {rows : Contacts V}
    (hSlope : ∀ a b, slope (T.pt a) (T.pt b) = -slope (points a) (points b))
    (h : ContactsValid T xs rows) : MinimumStops points xs rows := by
  induction h with
  | nil => exact MinimumStops.nil
  | stop hNil _ ih => exact MinimumStops.stop hNil ih
  | hit hMem hTop _ ih =>
    refine MinimumStops.hit hMem (fun v hv => ?_) ih
    have hCmp := hTop v hv
    rw [hSlope,hSlope] at hCmp
    exact le_of_neg_le_neg hCmp

private noncomputable def reflectTerrain (T : Terrain V) : Terrain V :=
  ⟨fun i => ((T.pt i).1,-(T.pt i).2), T.x_strict⟩

private noncomputable def reverseTerrain (T : Terrain V) : Terrain Vᵒᵈ :=
  ⟨fun i => (-(T.pt (OrderDual.ofDual i)).1,(T.pt (OrderDual.ofDual i)).2),
    fun {_ _} h => neg_lt_neg (T.x_strict h)⟩

private theorem reflect_slope (T : Terrain V) (a b : V) :
    slope ((reflectTerrain T).pt a) ((reflectTerrain T).pt b) = -slope (T.pt a) (T.pt b) := by
  unfold reflectTerrain slope
  rw [← neg_div]
  congr 1
  ring

private theorem reverse_slope (T : Terrain V) (a b : Vᵒᵈ) :
    slope ((reverseTerrain T).pt a) ((reverseTerrain T).pt b) =
      -slope (T.pt (OrderDual.ofDual a)) (T.pt (OrderDual.ofDual b)) := by
  unfold reverseTerrain slope
  rw [← div_neg]
  congr 1
  ring

/-- Build the upper initial horizon from any increasing input order. The
    executable predicate is the strict turn with the two contacts exchanged. -/
def initialUpper (leftTurn : V → V → V → Bool) (xs : List V) : Counted (List V × Contacts V) :=
  suffixContactsBy (fun z a b => leftTurn z b a) xs

theorem initialUpper_verified (T : Terrain V) (leftTurn : V → V → V → Bool)
    (hTurn : ∀ z a b, leftTurn z a b = true ↔ 0 < orient (T.pt z) (T.pt a) (T.pt b))
    (xs : List V) (hSorted : xs.Pairwise (· < ·)) :
    MinimumStops T.pt xs (initialUpper leftTurn xs).out.2 ∧ (initialUpper leftTurn xs).steps ≤ 52*xs.length+4 := by
  have hCmp (z a b : V) (hza : z < a) (hzb : z < b) : leftTurn z b a = true ↔
      slope ((reflectTerrain T).pt z) ((reflectTerrain T).pt a) <
        slope ((reflectTerrain T).pt z) ((reflectTerrain T).pt b) := by
    rw [reflect_slope,reflect_slope,neg_lt_neg_iff,hTurn,
      Projection.orient_anchor_pos_iff (T.x_strict hzb) (T.x_strict hza)]
    rfl
  obtain ⟨hStops,hSteps⟩ := suffixContactsBy_verified (reflectTerrain T) (fun z a b => leftTurn z b a) hCmp xs hSorted
  exact ⟨contacts_minimum (reflect_slope T) hStops,hSteps⟩

/-- The lower initial horizon uses the same linear procedure in reverse
    input order, with the horizontal coordinate reflected. -/
def initialLower (leftTurn : V → V → V → Bool) (xs : List V) : Counted (List Vᵒᵈ × Contacts Vᵒᵈ) :=
  suffixContactsBy (fun z a b : Vᵒᵈ => leftTurn (OrderDual.ofDual z) (OrderDual.ofDual b) (OrderDual.ofDual a))
    (xs.reverse.map OrderDual.toDual)

theorem initialLower_verified (T : Terrain V) (leftTurn : V → V → V → Bool)
    (hTurn : ∀ z a b, leftTurn z a b = true ↔ 0 < orient (T.pt z) (T.pt a) (T.pt b))
    (xs : List V) (hSorted : xs.Pairwise (· < ·)) :
    MinimumStops (T.pt ∘ OrderDual.ofDual) (xs.reverse.map OrderDual.toDual) (initialLower leftTurn xs).out.2 ∧
      (initialLower leftTurn xs).steps ≤ 52*xs.length+4 := by
  let U := reverseTerrain T
  let turn := fun z a b : Vᵒᵈ => leftTurn (OrderDual.ofDual z) (OrderDual.ofDual b) (OrderDual.ofDual a)
  let word := xs.reverse.map OrderDual.toDual
  have hCompare (z a b : Vᵒᵈ) (hza : z < a) (hzb : z < b) : turn z a b = true ↔
      slope (U.pt z) (U.pt a) < slope (U.pt z) (U.pt b) := by
    have hA := U.x_strict hza
    have hB := U.x_strict hzb
    have hFlip : orient (U.pt z) (U.pt a) (U.pt b) =
        orient (T.pt (OrderDual.ofDual z)) (T.pt (OrderDual.ofDual b)) (T.pt (OrderDual.ofDual a)) := by
      simp only [U,reverseTerrain,orient]
      ring
    rw [show turn z a b = true ↔ _ from hTurn _ _ _, ← hFlip, Projection.orient_anchor_pos_iff hA hB]
    rfl
  have hWord : word.Pairwise (· < ·) := List.pairwise_map.mpr (List.pairwise_reverse.mpr hSorted)
  obtain ⟨hStops,hSteps⟩ := suffixContactsBy_verified U turn hCompare word hWord
  refine ⟨contacts_minimum (reverse_slope T) hStops,?_⟩
  change (suffixContactsBy turn word).steps ≤ _
  simpa only [word,List.length_map,List.length_reverse] using hSteps

end ConvexLean.EmptyTriangleDualHorizon
