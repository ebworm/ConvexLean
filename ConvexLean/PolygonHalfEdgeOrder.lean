import ConvexLean.Directions
import ConvexLean.CutBuckets

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)
open CutSchedule (bucket bucket_get arrange arrange_out arrange_perm)

noncomputable section

variable {n m : Nat}

abbrev Edges (n m : Nat) := Vector (Fin n × Fin n) m
abbrev Dart (m : Nat) := Fin (2*m)

def reverse (d : Dart m) : Dart m :=
  if h : d.val < m then ⟨d.val+m,by omega⟩ else ⟨d.val-m,by have hi := d.isLt; omega⟩

theorem reverse_reverse (d : Dart m) : reverse (reverse d) = d := by
  have hi := d.isLt
  by_cases h : d.val < m
  · have hr : reverse d = ⟨d.val+m,by omega⟩ := by simp [reverse,h]
    rw [hr,reverse,dite_eq_right (show ¬ d.val+m < m by omega)]
    apply Fin.ext
    change d.val+m-m = d.val
    omega
  · have hr : reverse d = ⟨d.val-m,by omega⟩ := by simp [reverse,h]
    rw [hr,reverse,dite_eq_left (show d.val-m < m by omega)]
    apply Fin.ext
    change d.val-m+m = d.val
    omega

def endpoints (edges : Edges n m) (d : Dart m) : Fin n × Fin n :=
  if h : d.val < m then edges[d.val] else edges[d.val-m]'(by have hi := d.isLt; omega) |>.swap

theorem endpoints_reverse (edges : Edges n m) (d : Dart m) : endpoints edges (reverse d) = (endpoints edges d).swap := by
  have hi := d.isLt
  have hD : d.val+m-m = d.val := by omega
  by_cases h : d.val < m
  · have hNot : ¬ d.val+m < m := by omega
    simp [reverse,endpoints,h,hNot,hD]
  · have hYes : d.val-m < m := by omega
    simp [reverse,endpoints,h,hYes]

def source (edges : Edges n m) (d : Dart m) : Fin n := (endpoints edges d).1

def destination (edges : Edges n m) (d : Dart m) : Fin n := (endpoints edges d).2

theorem source_reverse (edges : Edges n m) (d : Dart m) : source edges (reverse d) = destination edges d := by
  simp [source,destination,endpoints_reverse]

theorem destination_reverse (edges : Edges n m) (d : Dart m) : destination edges (reverse d) = source edges d := by
  simp [source,destination,endpoints_reverse]

def dartKey (P : Input n) (edges : Edges n m) (d : Dart m) : Nat ×ₗ ℝ :=
  Directions.direction P (endpoints edges d)

private def keyLE (P : Input n) (edges : Edges n m) (a b : Dart m) : Bool :=
  decide (dartKey P edges a ≤ dartKey P edges b)

def polarRows (P : Input n) (edges : Edges n m) : Counted (List (List (Dart m))) :=
  let run := Cost.sort (keyLE P edges) 32 (List.finRange (2*m))
  let grouped := bucket n (fun d => (source edges d).val) run.out
  let rows := List.ofFn fun u : Fin n => grouped.out.getD u.val []
  ⟨rows,run.steps+grouped.steps+12*n+8⟩

theorem polarRows_row (P : Input n) (edges : Edges n m) (u : Fin n) :
    (polarRows P edges).out[u.val]'(by simp [polarRows]) =
      (Cost.sort (keyLE P edges) 32 (List.finRange (2*m))).out.filter (fun d => decide ((source edges d).val = u.val)) := by
  simp only [polarRows,List.getElem_ofFn]
  exact bucket_get _ _ _ u.isLt

theorem polarRows_sorted (P : Input n) (edges : Edges n m) (u : Fin n) :
    ((polarRows P edges).out[u.val]'(by simp [polarRows])).Pairwise
      (fun a b => dartKey P edges a ≤ dartKey P edges b) := by
  rw [polarRows_row]
  have h := Cost.sort_pairwise (keyLE P edges) 32 (List.finRange (2*m))
    (by intro a b c hab hbc; exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (by intro a b; simpa [keyLE,Bool.or_eq_true,decide_eq_true_eq] using le_total (dartKey P edges a) (dartKey P edges b))
  exact (h.imp (fun h => of_decide_eq_true h)).sublist List.filter_sublist

theorem polarRows_members (P : Input n) (edges : Edges n m) (u : Fin n) (d : Dart m) :
    d ∈ (polarRows P edges).out[u.val]'(by simp [polarRows]) ↔ source edges d = u := by
  rw [polarRows_row,List.mem_filter]
  constructor
  · exact fun h => Fin.ext (of_decide_eq_true h.2)
  · intro h
    exact ⟨(Cost.sort_perm (keyLE P edges) 32 (List.finRange (2*m))).mem_iff.mpr (List.mem_finRange d),by simp [h]⟩

theorem polarRows_perm (P : Input n) (edges : Edges n m) :
    (polarRows P edges).out.flatten.Perm (List.finRange (2*m)) := by
  let sorted := (Cost.sort (keyLE P edges) 32 (List.finRange (2*m))).out
  let index := fun d : Dart m => (source edges d).val
  have hRows : (polarRows P edges).out.flatten = (arrange n index sorted).out := by
    rw [arrange_out]
    simp only [polarRows,bucket_get _ _ _ (Fin.isLt _),index,sorted]
  rw [hRows]
  exact (arrange_perm n index sorted (fun d _ => (source edges d).isLt)).trans (Cost.sort_perm _ _ _)

private theorem polarRows_length (P : Input n) (edges : Edges n m) : (polarRows P edges).out.length = n := by
  simp [polarRows]

theorem polarRows_steps (P : Input n) (edges : Edges n m) :
    (polarRows P edges).steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+24*m+16*n+12 := by
  let sorted := Cost.sort (keyLE P edges) 32 (List.finRange (2*m))
  have hLen : sorted.out.length = 2*m := by simpa [sorted] using (Cost.sort_perm (keyLE P edges) 32 (List.finRange (2*m))).length_eq
  have hSort := Cost.sort_steps_log (keyLE P edges) 32 (List.finRange (2*m))
  rw [List.length_finRange] at hSort
  change sorted.steps ≤ 128*((2*m).log2+2)*max 1 (2*m) at hSort
  change sorted.steps+(bucket n (fun d => (source edges d).val) sorted.out).steps+12*n+8 ≤ _
  simp only [bucket,CutSchedule.scatter_steps,hLen]
  omega

private def rotateLeft {α : Type} (xs : List α) : List α := xs.drop 1 ++ xs.take 1

private theorem rotateLeft_perm {α : Type} (xs : List α) : (rotateLeft xs).Perm xs := by
  simpa only [rotateLeft,List.take_append_drop] using
    (List.perm_append_comm : (xs.drop 1 ++ xs.take 1).Perm (xs.take 1 ++ xs.drop 1))

private theorem zip_endpoints {α : Type} (xs ys : List α) (hLen : xs.length = ys.length) :
    ((xs.zip ys).map Prod.fst = xs) ∧ ((xs.zip ys).map Prod.snd = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hLen
    | cons y ys => simp [ih ys (by simpa using hLen)]

/-- Each pair takes an outgoing dart to the previous outgoing dart in the
    same cyclic counterclockwise list. -/
def clockwisePairs (row : List (Dart m)) : List (Dart m × Dart m) := (rotateLeft row).zip row

theorem clockwisePairs_maps (row : List (Dart m)) :
    ((clockwisePairs row).map Prod.fst).Perm row ∧ (clockwisePairs row).map Prod.snd = row := by
  obtain ⟨hF,hS⟩ := zip_endpoints (rotateLeft row) row (rotateLeft_perm row).length_eq
  exact ⟨hF ▸ rotateLeft_perm row,hS⟩

theorem clockwisePairs_cyclic (row : List (Dart m)) (a b : Dart m) : (a,b) ∈ clockwisePairs row ↔
    ∃ i : Fin row.length, row[i.val] = b ∧ (rotateLeft row)[i.val]'(by rw [(rotateLeft_perm row).length_eq]; exact i.isLt) = a := by
  simp only [clockwisePairs,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,h⟩
    have hZ : i < row.length := (Nat.lt_of_lt_of_le (by simpa only [List.length_zip] using hi) (Nat.min_le_right _ _))
    rw [List.getElem_zip] at h
    exact ⟨⟨i,hZ⟩,congrArg Prod.snd h,congrArg Prod.fst h⟩
  · rintro ⟨i,hB,hA⟩
    have hZ : i.val < ((rotateLeft row).zip row).length := by
      rw [List.length_zip,(rotateLeft_perm row).length_eq,Nat.min_self]
      exact i.isLt
    exact ⟨i.val,hZ,by rw [List.getElem_zip,hA,hB]⟩

def allClockwisePairs : List (List (Dart m)) → Counted (List (Dart m × Dart m))
  | [] => ⟨[],4⟩
  | row :: rows =>
    let suffix := allClockwisePairs rows
    ⟨clockwisePairs row ++ suffix.out,suffix.steps+28*row.length+8⟩

theorem allClockwisePairs_list (rows : List (List (Dart m))) :
    (allClockwisePairs rows).out = rows.flatMap clockwisePairs := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [allClockwisePairs,ih]

theorem allClockwisePairs_maps (rows : List (List (Dart m))) :
    (((allClockwisePairs rows).out.map Prod.fst).Perm rows.flatten) ∧
      (allClockwisePairs rows).out.map Prod.snd = rows.flatten := by
  induction rows with
  | nil => exact ⟨.nil,rfl⟩
  | cons row rows ih =>
    simp only [allClockwisePairs,List.map_append,List.flatten_cons]
    exact ⟨(clockwisePairs_maps row).1.append ih.1,congrArg₂ (·++·) (clockwisePairs_maps row).2 ih.2⟩

theorem allClockwisePairs_steps (rows : List (List (Dart m))) :
    (allClockwisePairs rows).steps = 28*rows.flatten.length+8*rows.length+4 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [allClockwisePairs,ih,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_succ]
    omega

end
end ConvexLean.PolygonVisibility.HalfEdge
