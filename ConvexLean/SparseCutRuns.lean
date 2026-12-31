import ConvexLean.CutHierarchyLookup
import ConvexLean.CutReplayPorts
import ConvexLean.OfflineRecordIds
import ConvexLean.VisibleHierarchyCosts

/-! Collect the auxiliary cut DAGs and build the stable per-vertex lists
    of their recorded ports. A port retains its cut and local node ID. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open Cost (Counted)
open DyadicCuts OfflineTimeTree
open scoped BigOperators

structure Port (H : ℕ) where
  cut : CutIndex H
  id : ℕ
  deriving DecidableEq

structure AtVertex (H : ℕ) where
  vertex : ℕ
  port : Port H
  op : Operation
  deriving DecidableEq

structure Result (H : ℕ) where
  cut : CutIndex H
  runtime : Runtime

def run {H : ℕ} (tables : CutIndex H → Arrays) :
    List (CutIndex H) → Counted (List (Result H))
  | [] => ⟨[],4⟩
  | i :: is =>
    let current := runCut (tables i)
    let tail := run tables is
    ⟨⟨i,current.out⟩ :: tail.out,current.steps+tail.steps+8⟩

theorem run_steps {H : ℕ} (tables : CutIndex H → Arrays) (is : List (CutIndex H)) :
    (run tables is).steps = (is.map fun i => (runCut (tables i)).steps).sum + 8*is.length + 4 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [run,ih,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem run_mem {H : ℕ} (tables : CutIndex H → Arrays) {is : List (CutIndex H)} {r : Result H} :
    r ∈ (run tables is).out ↔ r.cut ∈ is ∧ r.runtime = (runCut (tables r.cut)).out := by
  induction is with
  | nil => simp [run]
  | cons i is ih =>
    simp only [run,List.mem_cons,ih]
    constructor
    · rintro (rfl | ⟨h,hR⟩)
      · exact ⟨Or.inl rfl,rfl⟩
      · exact ⟨Or.inr h,hR⟩
    · rintro ⟨rfl | h,hR⟩
      · exact Or.inl (by cases r; simp_all)
      · exact Or.inr ⟨h,hR⟩

theorem record_count {H : ℕ} (tables : CutIndex H → Arrays) {is : List (CutIndex H)} {r : Result H}
    (hBound : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    (h : r ∈ (run tables is).out) : r.runtime.records.length ≤ 6 * (tables r.cut).side := by
  rw [(run_mem tables |>.mp h).2]
  have hL := congrArg List.length (runCut_trace (tables r.cut) (hBound r.cut))
  simp only [List.length_reverse,List.length_map] at hL
  rw [hL]
  exact program_length_le _

def output (i : CutIndex H) : Operation × Option ℕ → Option (AtVertex H)
  | (op@(.write _ x _),some id) => some ⟨base i+x,⟨i,id⟩,op⟩
  | _ => none

def input (i : CutIndex H) : Operation × Option ℕ → Option (AtVertex H)
  | (op@(.query y _ _),some id) => some ⟨base i+side i+y,⟨i,id⟩,op⟩
  | _ => none

def outgoing {H : ℕ} (runs : List (Result H)) : List (AtVertex H) :=
  runs.flatMap fun r => r.runtime.records.reverse.filterMap (output r.cut)

def incoming {H : ℕ} (runs : List (Result H)) : List (AtVertex H) :=
  runs.reverse.flatMap fun r => r.runtime.records.filterMap (input r.cut)

theorem mem_outgoing {H : ℕ} {runs : List (Result H)} {p : AtVertex H} :
    p ∈ outgoing runs ↔ ∃ r ∈ runs, ∃ y x id first,
      (Operation.write y x first,some id) ∈ r.runtime.records ∧
      p = ⟨base r.cut+x,⟨r.cut,id⟩,.write y x first⟩ := by
  simp only [outgoing,List.mem_flatMap,List.mem_filterMap,List.mem_reverse]
  constructor
  · rintro ⟨r,hr,⟨op,code⟩,hRec,hP⟩
    cases op with
    | query => simp [output] at hP
    | write y x first =>
      cases code with
      | none => simp [output] at hP
      | some id => exact ⟨r,hr,y,x,id,first,hRec,(Option.some.inj hP).symm⟩
  · rintro ⟨r,hr,y,x,id,first,hRec,rfl⟩
    exact ⟨r,hr,(.write y x first,some id),hRec,rfl⟩

theorem mem_incoming {H : ℕ} {runs : List (Result H)} {p : AtVertex H} :
    p ∈ incoming runs ↔ ∃ r ∈ runs, ∃ y lo hi id,
      (Operation.query y lo hi,some id) ∈ r.runtime.records ∧
      p = ⟨base r.cut+side r.cut+y,⟨r.cut,id⟩,.query y lo hi⟩ := by
  simp only [incoming,List.mem_flatMap,List.mem_filterMap,List.mem_reverse]
  constructor
  · rintro ⟨r,hr,⟨op,code⟩,hRec,hP⟩
    cases op with
    | write => simp [input] at hP
    | query y lo hi =>
      cases code with
      | none => simp [input] at hP
      | some id => exact ⟨r,hr,y,lo,hi,id,hRec,(Option.some.inj hP).symm⟩
  · rintro ⟨r,hr,y,lo,hi,id,hRec,rfl⟩
    exact ⟨r,hr,(.query y lo hi,some id),hRec,rfl⟩

def totalRecords {H : ℕ} (runs : List (Result H)) : ℕ := (runs.map fun r => r.runtime.records.length).sum

theorem totalRecords_run {H : ℕ} (tables : CutIndex H → Arrays) (is : List (CutIndex H))
    (hBound : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    totalRecords (run tables is).out ≤ 6*(is.map (fun i => (tables i).side)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hI := congrArg List.length (runCut_trace (tables i) (hBound i))
    simp only [List.length_reverse,List.length_map] at hI
    have hJ := program_length_le (tables i)
    simp only [run,totalRecords,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem outgoing_length {H : ℕ} (runs : List (Result H)) : (outgoing runs).length ≤ totalRecords runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    have hh := List.length_filterMap_le (f := output r.cut) (l := r.runtime.records.reverse)
    simp only [outgoing,totalRecords,List.flatMap_cons,List.length_append,List.length_reverse,List.map_cons,
      List.sum_cons] at *
    omega

private theorem incoming_length_aux {H : ℕ} (runs : List (Result H)) :
    (runs.flatMap fun r => r.runtime.records.filterMap (input r.cut)).length ≤ totalRecords runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    have hh := List.length_filterMap_le (f := input r.cut) (l := r.runtime.records)
    simp only [totalRecords,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons] at *
    omega

theorem incoming_length {H : ℕ} (runs : List (Result H)) : (incoming runs).length ≤ totalRecords runs := by
  unfold incoming
  have h := incoming_length_aux runs.reverse
  simpa only [totalRecords,List.map_reverse,List.sum_reverse] using h

structure Lists (H : ℕ) where
  leftPorts : Array (List (AtVertex H))
  rightPorts : Array (List (AtVertex H))

def group {H : ℕ} (n : ℕ) (runs : List (Result H)) : Counted (Lists H) :=
  let a := bucket n AtVertex.vertex (outgoing runs)
  let b := bucket n AtVertex.vertex (incoming runs)
  ⟨⟨a.out,b.out⟩,a.steps+b.steps+24*totalRecords runs+16*runs.length+8⟩

theorem group_steps {H : ℕ} (n : ℕ) (runs : List (Result H)) :
    (group n runs).steps ≤ 48*totalRecords runs + 16*runs.length + 8*n+16 := by
  have hL := outgoing_length runs
  have hR := incoming_length runs
  simp only [group,bucket,scatter_steps]
  omega

theorem outgoing_get {H n v : ℕ} (runs : List (Result H)) (hv : v < n) :
    (group n runs).out.leftPorts.getD v [] = (outgoing runs).filter (fun q => decide (q.vertex = v)) :=
  bucket_get _ _ _ hv

theorem incoming_get {H n v : ℕ} (runs : List (Result H)) (hv : v < n) :
    (group n runs).out.rightPorts.getD v [] = (incoming runs).filter (fun q => decide (q.vertex = v)) :=
  bucket_get _ _ _ hv

def prepare {H : ℕ} (n : ℕ) (tables : CutIndex H → Arrays) :
    Counted (List (Result H) × Lists H) :=
  let runs := run tables (VisibleHierarchy.cutList H)
  let ports := group n runs.out
  ⟨(runs.out,ports.out),runs.steps+ports.steps+8⟩

theorem prepare_steps {H : ℕ} (n : ℕ) (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i)
    (hBound : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    (prepare n tables).steps ≤ (∑ i, (runCut (tables i)).steps) + 312*(H*2^H) + 8*n+28 := by
  let cuts := VisibleHierarchy.cutList H
  let runs := run tables cuts
  let sideTotal := (cuts.map (fun i => (tables i).side)).sum
  have hSet : cuts.toFinset = Finset.univ := by
    ext i
    simp [cuts,VisibleHierarchy.cutList_mem]
  have hSum (f : CutIndex H → ℕ) : (cuts.map f).sum = ∑ i, f i := by
    rw [← List.sum_toFinset _ (VisibleHierarchy.cutList_nodup H),hSet]
  have hCount : runs.out.length = cuts.length := by
    change (run tables cuts).out.length = cuts.length
    induction cuts with
    | nil => rfl
    | cons i is ih => simp [run,ih]
  have hLength : cuts.length ≤ sideTotal := by
    change cuts.length ≤ (cuts.map fun i => (tables i).side).sum
    induction cuts with
    | nil => rfl
    | cons i is ih =>
      have hP : 0 < (tables i).side := by rw [hSide]; exact Nat.pow_pos (by decide)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have hTotal : sideTotal ≤ H*2^H := by
    dsimp only [sideTotal]
    rw [hSum]
    simpa only [hSide] using VisibleHierarchyCosts.cutList_side_budget H
  have hReads : runs.steps = (∑ i, (runCut (tables i)).steps) + 8*cuts.length + 4 := by
    rw [show runs = run tables cuts from rfl,run_steps,hSum]
  have hGroups := group_steps n runs.out
  have hRecords : totalRecords runs.out ≤ 6*sideTotal := totalRecords_run tables cuts hBound
  change runs.steps + (group n runs.out).steps + 8 ≤ _
  rw [hReads]
  omega

theorem prepare_out_mem {H n : ℕ} (tables : CutIndex H → Arrays) {v : ℕ} (hv : v < n)
    {p : AtVertex H} : p ∈ (prepare n tables).out.2.leftPorts.getD v [] ↔
      p.vertex = v ∧ ∃ i y x id first, (Operation.write y x first,some id) ∈ (runCut (tables i)).out.records ∧
      p = ⟨base i+x,⟨i,id⟩,.write y x first⟩ := by
  rw [prepare,outgoing_get _ hv,List.mem_filter,decide_eq_true_eq,mem_outgoing]
  constructor
  · rintro ⟨⟨r,hr,y,x,id,first,hm,rfl⟩,hv⟩
    rw [(run_mem tables |>.mp hr).2] at hm
    exact ⟨hv,r.cut,y,x,id,first,hm,rfl⟩
  · rintro ⟨hV,i,y,x,id,first,hm,rfl⟩
    have hr := (run_mem tables (is := VisibleHierarchy.cutList H) (r := ⟨i,(runCut (tables i)).out⟩)).mpr
      ⟨VisibleHierarchy.cutList_mem _,rfl⟩
    exact ⟨⟨_,hr,y,x,id,first,hm,rfl⟩,hV⟩

theorem prepare_in_mem {H n : ℕ} (tables : CutIndex H → Arrays) {v : ℕ} (hv : v < n)
    {p : AtVertex H} : p ∈ (prepare n tables).out.2.rightPorts.getD v [] ↔
      p.vertex = v ∧ ∃ i y lo hi id,
        (Operation.query y lo hi,some id) ∈ (runCut (tables i)).out.records ∧
        p = ⟨base i+side i+y,⟨i,id⟩,.query y lo hi⟩ := by
  rw [prepare,incoming_get _ hv,List.mem_filter,decide_eq_true_eq,mem_incoming]
  constructor
  · rintro ⟨⟨r,hr,y,lo,hi,id,hm,rfl⟩,hv⟩
    rw [(run_mem tables |>.mp hr).2] at hm
    exact ⟨hv,r.cut,y,lo,hi,id,hm,rfl⟩
  · rintro ⟨hV,i,y,lo,hi,id,hm,rfl⟩
    have hr := (run_mem tables (is := VisibleHierarchy.cutList H) (r := ⟨i,(runCut (tables i)).out⟩)).mpr
      ⟨VisibleHierarchy.cutList_mem _,rfl⟩
    exact ⟨⟨_,hr,y,lo,hi,id,hm,rfl⟩,hV⟩

end ConvexLean.CutSchedule.SparseCutRuns
