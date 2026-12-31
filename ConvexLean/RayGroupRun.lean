import ConvexLean.RayCutBatch
import ConvexLean.RayGroups

/-! Ordered batches for one side of a dyadic cut. -/

namespace ConvexLean.RaySearch

open Cost (Counted)
open RayLayout (padded)
open RayPreprocess (Directory)
open RayGroups

variable {V : Type*} [LinearOrder V]

def activeJob (row : V × CutChoice V) : Option (Job V) :=
  match row.2 with
  | .fire contact => some ⟨row.1, contact⟩
  | _ => none

theorem activeJob_some {row : V × CutChoice V} {J : Job V} (h : activeJob row = some J) :
    row = (J.origin, .fire J.contact) := by
  obtain ⟨p, choice⟩ := row
  cases choice <;> simp_all [activeJob]
  cases h
  exact ⟨rfl, rfl⟩

def Job.reach (J : Job V) (pos : V → ℕ) : ℕ := max 1 (pos J.contact - pos J.origin)

structure LeftCoordinates (cut : OrderedGraph.Cut V) (pos : V → ℕ) (h : ℕ) : Prop where
  interval : cut.LeftInterval
  bound : ∀ v ∈ cut.left, pos v < 2 ^ h
  ordered : ∀ a ∈ cut.left, ∀ b ∈ cut.left, a < b → pos a < pos b

theorem fire_lastInside (T : Terrain V) {cut : OrderedGraph.Cut V} (hI : cut.LeftInterval)
    {p r : V} (hp : p ∈ cut.left) (h : (CutChoice.fire r).Valid T cut p) :
    T.visibilityGraph.lastInsideLeft cut p = (r : WithBot V) := by
  classical
  have hLast := earliestSlopeMaximum_lastVisible T (fun _ hz _ hpz hzr => hI hp hz hpz.le hzr.le) h.1
  refine le_antisymm ?_ (T.visibilityGraph.le_lastInsideLeft h.1.mem hLast.1)
  apply Finset.max_le
  intro v hv
  exact WithBot.coe_le_coe.mpr (hLast.2 v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)

theorem jobs_reach_bound {T : Terrain V} {cut : OrderedGraph.Cut V} {h : ℕ} {pos : V → ℕ}
    (coords : LeftCoordinates cut pos h) (J : Job V) (hJ : (CutChoice.fire J.contact).Valid T cut J.origin) :
    J.reach pos ≤ 2 ^ h := by
  have hLt := coords.bound J.contact hJ.1.mem
  have hPos : 0 < (2 : ℕ) ^ h := Nat.pow_pos (by decide)
  unfold Job.reach
  omega

theorem grouped_monotone (T : Terrain V) (cut : OrderedGraph.Cut V) (hCap : T.visibilityGraph.Capped)
    {pos : V → ℕ} {h : ℕ} (coords : LeftCoordinates cut pos h)
    (jobs : List (Job V)) (hOrd : jobs.Pairwise (fun a b => a.origin < b.origin))
    (hJobs : ∀ J ∈ jobs, J.origin ∈ cut.left ∧ (CutChoice.fire J.contact).Valid T cut J.origin)
    {i : ℕ} (hi : i < 2 * 2 ^ h) :
    (((groupRows (table h).out (pos ∘ Job.origin) (fun J => J.reach pos) jobs).out.getD i []).map
      (fun J => T.visibilityGraph.firstAcross cut J.origin)).Pairwise (· ≤ ·) := by
  have hReach (J : Job V) (hJ : J ∈ jobs) := jobs_reach_bound coords J (hJobs J hJ).2
  rw [groupRows_lookup h _ _ jobs hi hReach, List.pairwise_map, List.pairwise_filter]
  apply List.Pairwise.imp_of_mem _ hOrd
  intro J K hJ hK hOrd hGroupJ hGroupK
  obtain ⟨hJL, hValJ⟩ := hJobs J hJ
  obtain ⟨hKL, hValK⟩ := hJobs K hK
  have hKey := (of_decide_eq_true hGroupJ).trans (of_decide_eq_true hGroupK).symm
  obtain ⟨hClass, hGroup⟩ := groupId_same (h := h) (r := J.reach pos) (s := K.reach pos)
    (by unfold Job.reach; omega) (by unfold Job.reach; omega) (hReach J hJ) (hReach K hK)
    (coords.bound _ hJL) (coords.bound _ hKL) hKey
  have hLogJ : (J.reach pos).log2 ≤ h := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.log2_self_le (by unfold Job.reach; omega)).trans (hReach J hJ))
  have hLogK : (K.reach pos).log2 ≤ h := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.log2_self_le (by unfold Job.reach; omega)).trans (hReach K hK))
  have hExp : (J.reach pos).log2 = (K.reach pos).log2 := by omega
  rw [← hExp] at hGroup
  have hBefore := OrderedGraph.same_dyadic_block_lt_reach (coords.ordered _ hJL _ hKL hOrd)
    (Nat.pow_pos (by decide)) hGroup (Nat.log2_self_le (by unfold Job.reach; omega))
  have hBefore' : K.origin < J.contact := by
    contrapose! hBefore
    rcases hBefore.eq_or_lt with hEq | hLt
    · exact le_of_eq (congrArg pos hEq)
    · exact (coords.ordered _ hValJ.1.mem _ hKL hLt).le
  obtain ⟨v, _, hv⟩ := hValK.2
  exact (T.visibilityGraph.left_group_order hCap hOrd hBefore'
    (fire_lastInside T coords.interval hJL hValJ) hv).1

noncomputable def runGroup {T : Terrain V} (atSlot : ℕ → Option V) (base h : ℕ)
    (dir : Directory T (padded atSlot base h)) (jobs : List (Job V)) : Counted (List (V × V)) :=
  if jobs.isEmpty then ⟨[], 6⟩ else
    let k := jobs.length.log2
    let d := h - k
    if he : d + k = h then
      let result := runCutBatch atSlot d k base (he.symm ▸ dir) jobs
      ⟨(jobs.map Job.origin).zip (result.out.getD []), result.steps + 12 * jobs.length + 12⟩
    else ⟨[], 12⟩

private theorem log2_div_le (h m : ℕ) (hm : 0 < m) (hM : m ≤ 2 ^ h) :
    (2 ^ h / m).log2 ≤ h - m.log2 := by
  have hk : m.log2 ≤ h := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.log2_self_le hm.ne').trans hM)
  have hBound := Nat.div_le_div_left (a := 2 ^ h) (Nat.log2_self_le hm.ne') (Nat.pow_pos (by decide))
  rw [Nat.pow_div hk (by decide)] at hBound
  have hPos : 0 < 2 ^ h / m := Nat.div_pos hM hm
  have hp := ((Nat.le_log2 hPos.ne').mp (le_refl (2 ^ h / m).log2)).trans hBound
  exact (Nat.pow_le_pow_iff_right (by decide)).mp hp

private theorem zip_map_same {A B C : Type*} (f : A → B) (g : A → C) (xs : List A) :
    (xs.map f).zip (xs.map g) = xs.map (fun x => (f x, g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem runGroup_verified {T : Terrain V} (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base h : ℕ) (dir : Directory T (padded atSlot base h)) (cut : OrderedGraph.Cut V)
    (hRight : (padded atSlot base h).vertices = cut.right) (jobs : List (Job V))
    (hSize : jobs.length ≤ 2 ^ h)
    (hJobs : ∀ J ∈ jobs, (CutChoice.fire J.contact).Valid T cut J.origin)
    (hMono : (jobs.map (fun J => T.visibilityGraph.firstAcross cut J.origin)).Pairwise (· ≤ ·)) :
    (runGroup atSlot base h dir jobs).out = jobs.map (fun J => (J.origin, J.answer T cut)) ∧
      (runGroup atSlot base h dir jobs).steps ≤ 256 * OccupiedCells.allowance h jobs.length + 16 := by
  classical
  by_cases hEmpty : jobs = []
  · subst jobs
    simp [runGroup, OccupiedCells.allowance]
  have hPos : 0 < jobs.length := List.length_pos_iff.mpr hEmpty
  have hk : jobs.length.log2 ≤ h := (Nat.pow_le_pow_iff_right (by decide)).mp
    ((Nat.log2_self_le hPos.ne').trans hSize)
  have he : h - jobs.length.log2 + jobs.length.log2 = h := Nat.sub_add_cancel hk
  have hn : jobs.isEmpty = false := by simpa using hEmpty
  obtain ⟨hOut, hCost⟩ := runCutBatch_verified atSlot hSlot base (h - jobs.length.log2)
    jobs.length.log2 (he.symm ▸ dir) cut (by simpa only [he] using hRight) jobs hPos
    (by simpa only [he] using hSize) rfl hJobs hMono
  simp only [runGroup, hn, Bool.false_eq_true, ite_false, dite_eq_left he, hOut, Option.getD_some]
  constructor
  · exact zip_map_same _ _ _
  · have hLog : (2 ^ (h - jobs.length.log2 + jobs.length.log2) / jobs.length).log2 ≤ h - jobs.length.log2 := by
      rw [he]
      exact log2_div_le h jobs.length hPos hSize
    have hCharge := Nat.mul_le_mul_left jobs.length
      (show 1 + (2 ^ (h - jobs.length.log2 + jobs.length.log2) / jobs.length).log2 ≤
        3 + h - jobs.length.log2 by omega)
    have hLength : jobs.length ≤ jobs.length * (3 + h - jobs.length.log2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    unfold OccupiedCells.allowance
    omega

end ConvexLean.RaySearch
