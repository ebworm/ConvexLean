import ConvexLean.SparseLiveAssembly

/-! Charge the compatibility test when the shared cursor actually calls it. -/
namespace ConvexLean.CutSchedule.SparseMeasuredEntry

open Cost (Counted)
open SparseCutRuns SparseLivePorts
open scoped BigOperators

variable {I O : Type*} {n H : ℕ} {G : OrderedGraph (Fin n)}

def seek (ok : O → Counted Bool) : List O → Counted (ℕ × List O)
  | [] => ⟨(0,[]),4⟩
  | y :: ys =>
    let test := ok y
    if test.out then ⟨(0,y :: ys),test.steps+8⟩
    else
      let r := seek ok ys
      ⟨(r.out.1+1,r.out.2),r.steps+test.steps+8⟩

theorem seek_out (ok : O → Counted Bool) (ys : List O) :
    (seek ok ys).out = (ChoiceSweep.seek (fun y => (ok y).out) ys).out := by
  induction ys with
  | nil => rfl
  | cons y ys ih => cases h : (ok y).out <;> simp [seek,ChoiceSweep.seek,h,ih]

theorem seek_steps (ok : O → Counted Bool) (B : ℕ) (hBound : ∀ y, (ok y).steps ≤ B) (ys : List O) :
    (seek ok ys).steps ≤ (B+1)*(ChoiceSweep.seek (fun y => (ok y).out) ys).steps := by
  induction ys with
  | nil =>
    change 4 ≤ (B+1)*4
    omega
  | cons y ys ih =>
    have hy := hBound y
    cases h : (ok y).out <;> simp only [seek,ChoiceSweep.seek,h,Bool.false_eq_true,
      ite_false,ite_true,Nat.mul_add] <;> omega

def scanFrom (ok : I → O → Counted Bool) : List I → ℕ → List O → Counted (List (I × ℕ))
  | [], _, _ => ⟨[],4⟩
  | x :: xs, j, ys =>
    let s := seek (ok x) ys
    let k := j + s.out.1
    let r := scanFrom ok xs k s.out.2
    ⟨(x,k) :: r.out,s.steps+r.steps+12⟩

theorem scanFrom_out (ok : I → O → Counted Bool) (xs : List I) (j : ℕ) (ys : List O) :
    (scanFrom ok xs j ys).out = (ChoiceSweep.scanFrom (fun x y => (ok x y).out) xs j ys).out := by
  induction xs generalizing j ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanFrom,ChoiceSweep.scanFrom,seek_out,ih]

theorem scanFrom_steps (ok : I → O → Counted Bool) (B : ℕ) (hBound : ∀ x y, (ok x y).steps ≤ B)
    (xs : List I) (j : ℕ) (ys : List O) :
    (scanFrom ok xs j ys).steps ≤ (B+1)*(ChoiceSweep.scanFrom (fun x y => (ok x y).out) xs j ys).steps := by
  induction xs generalizing j ys with
  | nil =>
    change 4 ≤ (B+1)*4
    omega
  | cons x xs ih =>
    let m := seek (ok x) ys
    let t := ChoiceSweep.seek (fun y => (ok x y).out) ys
    have h := seek_steps (ok x) B (hBound x) ys
    have ho : m.out = t.out := seek_out (ok x) ys
    have hm := ih (j+t.out.1) t.out.2
    change m.steps ≤ (B+1)*t.steps at h
    change m.steps+(scanFrom ok xs (j+m.out.1) m.out.2).steps+12 ≤
      (B+1)*(t.steps+(ChoiceSweep.scanFrom (fun x y => (ok x y).out) xs (j+t.out.1) t.out.2).steps+12)
    rw [ho,Nat.mul_add,Nat.mul_add]
    omega

def row (lists : Lists H) (v : Fin n) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Counted Bool) (inRep outRep : AtVertex H → Fin n) :
    Counted (List (SparseEntryTable.Row H)) :=
  let ins := lists.rightPorts.getD v.val []
  let outs := lists.leftPorts.getD v.val []
  let s := scanFrom (fun p q => test (inRep p) (outRep q)) (ins.filter keepIn) 0 (outs.filter keepOut)
  ⟨s.out,4*ins.length+4*outs.length+s.steps+4⟩

theorem row_out (lists : Lists H) (v : Fin n) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Counted Bool) (inRep outRep : AtVertex H → Fin n) :
    (row lists v keepIn keepOut test inRep outRep).out =
      (SparseCutChoices.runAt lists v keepIn keepOut (fun a b => (test a b).out) inRep outRep).out :=
  scanFrom_out ..

theorem row_steps (lists : Lists H) (v : Fin n) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Counted Bool) (inRep outRep : AtVertex H → Fin n)
    (B : ℕ) (hBound : ∀ x y, (test x y).steps ≤ B) :
    (row lists v keepIn keepOut test inRep outRep).steps ≤
      (B+1)*(SparseCutChoices.runAt lists v keepIn keepOut (fun a b => (test a b).out) inRep outRep).steps := by
  let ins := lists.rightPorts.getD v.val []
  let outs := lists.leftPorts.getD v.val []
  let actual := (scanFrom (fun p q => test (inRep p) (outRep q)) (ins.filter keepIn) 0 (outs.filter keepOut)).steps
  let old := (ChoiceSweep.scanFrom (fun p q => (test (inRep p) (outRep q)).out)
    (ins.filter keepIn) 0 (outs.filter keepOut)).steps
  have h := scanFrom_steps (fun p q => test (inRep p) (outRep q)) B
    (fun p q => hBound (inRep p) (outRep q)) (ins.filter keepIn) 0 (outs.filter keepOut)
  change actual ≤ (B+1)*old at h
  change 4*ins.length+4*outs.length+actual+4 ≤ (B+1)*(4*ins.length+4*outs.length+old+4)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have hi : 4*ins.length ≤ (B+1)*(4*ins.length) := Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
  have ho : 4*outs.length ≤ (B+1)*(4*outs.length) := Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
  omega

def entries (offsets : SparsePortOffsets.Layout) (lists : Lists H) (n : ℕ)
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Counted Bool)
    (inRep outRep : AtVertex H → Fin n) : Counted (Array (Option ℕ)) :=
  let scans := List.ofFn fun v : Fin n => row lists v keepIn keepOut test inRep outRep
  let rows := (scans.map Counted.out).flatten
  let placed := SparseEntryTable.scatter offsets rows (Array.replicate offsets.total none)
  ⟨placed.out,(scans.map Counted.steps).sum+8*rows.length+8*n+8+placed.steps+4*offsets.total+4⟩

theorem entries_out (offsets : SparsePortOffsets.Layout) (lists : Lists H) (n : ℕ)
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Counted Bool)
    (inRep outRep : AtVertex H → Fin n) :
    (entries offsets lists n keepIn keepOut test inRep outRep).out =
      (SparseEntryTable.build offsets lists n keepIn keepOut (fun a b => (test a b).out) inRep outRep).out := by
  simp [entries,SparseEntryTable.build,SparseEntryTable.rows,List.map_ofFn,Function.comp_def,row_out]

theorem entries_steps (offsets : SparsePortOffsets.Layout) (lists : Lists H) (n : ℕ)
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Counted Bool)
    (inRep outRep : AtVertex H → Fin n) (B : ℕ) (hBound : ∀ x y, (test x y).steps ≤ B) :
    (entries offsets lists n keepIn keepOut test inRep outRep).steps ≤
      (B+1)*(SparseEntryTable.build offsets lists n keepIn keepOut (fun a b => (test a b).out) inRep outRep).steps := by
  let scans := fun v : Fin n => row lists v keepIn keepOut test inRep outRep
  let old := fun v : Fin n => SparseCutChoices.runAt lists v keepIn keepOut (fun a b => (test a b).out) inRep outRep
  let rows := (List.ofFn fun v => (old v).out).flatten
  let scatter := SparseEntryTable.scatter offsets rows (Array.replicate offsets.total none)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ =>
    row_steps lists v keepIn keepOut test inRep outRep B hBound)
  rw [← Finset.mul_sum] at h
  simp only [entries,SparseEntryTable.build,SparseEntryTable.rows,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,row_out]
  change (∑ v, (scans v).steps)+8*rows.length+8*n+8+scatter.steps+4*offsets.total+4 ≤
    (B+1)*((∑ v, (old v).steps)+8*rows.length+8*n+8+scatter.steps+4*offsets.total+4)
  rw [show (∑ v : Fin n, (scans v).steps)+8*rows.length+8*n+8+scatter.steps+4*offsets.total+4 =
    (∑ v : Fin n, (scans v).steps)+(8*rows.length+8*n+8+scatter.steps+4*offsets.total+4) by omega]
  rw [show (∑ v : Fin n, (old v).steps)+8*rows.length+8*n+8+scatter.steps+4*offsets.total+4 =
    (∑ v : Fin n, (old v).steps)+(8*rows.length+8*n+8+scatter.steps+4*offsets.total+4) by omega, Nat.mul_add]
  exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ (Nat.succ_pos B))

open DyadicCuts

def prepare (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Counted Bool) : Counted (SparseLiveAssembly.Prepared H) :=
  let raw := SparseCutRuns.prepare n F.arrays
  let mates := makeAll F.arrays hG
  let trim := SparseLiveAssembly.prune n raw.out.2 mates.out
  let offsets := SparsePortOffsets.build raw.out.1
  let table := entries offsets.out raw.out.2 n (keepInput mates.out) (keepOutput mates.out)
    test (SparseLiveAssembly.inputRank fallback mates.out) (SparseLiveAssembly.outputRank fallback mates.out)
  ⟨⟨raw.out.1,trim.out,offsets.out,table.out⟩,
    raw.steps+mates.steps+trim.steps+offsets.steps+table.steps+8⟩

theorem prepare_out (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Counted Bool) :
    (prepare F hG fallback test).out = (SparseLiveAssembly.prepare F hG fallback (fun a b => (test a b).out)).out := by
  simp [prepare,SparseLiveAssembly.prepare,entries_out]

theorem prepare_steps (F : CutFamily G H) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (fallback : Fin n) (test : Fin n → Fin n → Counted Bool) (B : ℕ) (hBound : ∀ x y, (test x y).steps ≤ B) :
    (prepare F hG fallback test).steps ≤
      (B+1)*(SparseLiveAssembly.prepare F hG fallback (fun a b => (test a b).out)).steps := by
  let raw := SparseCutRuns.prepare n F.arrays
  let mates := makeAll F.arrays hG
  let trim := SparseLiveAssembly.prune n raw.out.2 mates.out
  let offsets := SparsePortOffsets.build raw.out.1
  have h := entries_steps offsets.out raw.out.2 n (keepInput mates.out) (keepOutput mates.out)
    test (SparseLiveAssembly.inputRank fallback mates.out) (SparseLiveAssembly.outputRank fallback mates.out) B hBound
  let other := raw.steps+mates.steps+trim.steps+offsets.steps
  let actual := (entries offsets.out raw.out.2 n (keepInput mates.out) (keepOutput mates.out)
    test (SparseLiveAssembly.inputRank fallback mates.out) (SparseLiveAssembly.outputRank fallback mates.out)).steps
  let old := (SparseEntryTable.build offsets.out raw.out.2 n (keepInput mates.out) (keepOutput mates.out)
    (fun a b => (test a b).out) (SparseLiveAssembly.inputRank fallback mates.out)
    (SparseLiveAssembly.outputRank fallback mates.out)).steps
  change actual ≤ (B+1)*old at h
  change other+actual+8 ≤ (B+1)*(other+old+8)
  rw [Nat.mul_add,Nat.mul_add]
  have ho : other ≤ (B+1)*other := Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
  omega

end ConvexLean.CutSchedule.SparseMeasuredEntry
