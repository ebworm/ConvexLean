import ConvexLean.CliqueChoices
import ConvexLean.Cost

/-! A shared cursor computes the first compatible output for each input.
    Later inputs reuse the cursor because their compatible suffixes shrink. -/

namespace ConvexLean.CutSchedule.ChoiceSweep

open Cost (Counted)

variable {I O : Type*}

def seek (ok : O → Bool) : List O → Counted (ℕ × List O)
  | [] => ⟨(0,[]),4⟩
  | y :: ys =>
    if ok y then ⟨(0,y :: ys),8⟩
    else
      let r := seek ok ys
      ⟨(r.out.1+1,r.out.2),r.steps+8⟩

theorem seek_steps (ok : O → Bool) (ys : List O) :
    (seek ok ys).steps + 8*(seek ok ys).out.2.length ≤ 8*ys.length+8 := by
  induction ys with
  | nil => exact (by decide : 4 ≤ 8)
  | cons y ys ih =>
    by_cases h : ok y = true
    · simp only [seek, ite_eq_left h, List.length_cons, Nat.mul_succ]
      omega
    · simp only [seek, ite_eq_right h, List.length_cons, Nat.mul_succ]
      omega

theorem seek_spec (ok : O → Bool) (ys : List O) (hOrder : ys.Pairwise (fun a b => ok a = true → ok b = true)) :
    let r := seek ok ys
    r.out.1 ≤ ys.length ∧ r.out.2 = ys.drop r.out.1 ∧
      ∀ i y, ys[i]? = some y → (ok y = true ↔ r.out.1 ≤ i) := by
  induction ys with
  | nil => simp [seek]
  | cons z zs ih =>
    obtain ⟨hZ,hTail⟩ := List.pairwise_cons.mp hOrder
    by_cases h : ok z = true
    · have he : seek ok (z :: zs) = ⟨(0,z :: zs),8⟩ := by simp [seek,h]
      rw [he]
      refine ⟨Nat.zero_le _, rfl, ?_⟩
      intro i y hy
      constructor
      · intro _
        exact Nat.zero_le _
      · intro _
        cases i with
        | zero =>
          have e : z = y := by simpa using hy
          exact e ▸ h
        | succ i =>
          have hym : y ∈ zs := List.mem_of_getElem? (by simpa using hy)
          exact hZ y hym h
    · have he : seek ok (z :: zs) =
          ⟨((seek ok zs).out.1+1,(seek ok zs).out.2),(seek ok zs).steps+8⟩ := by simp [seek,h]
      rw [he]
      obtain ⟨hLen,hDrop,hIx⟩ := ih hTail
      refine ⟨Nat.succ_le_succ hLen, ?_, ?_⟩
      · simpa only [List.drop_succ_cons] using hDrop
      · intro i y hy
        cases i with
        | zero =>
          have e : z = y := by simpa using hy
          simp [← e,h]
        | succ i => simpa only [Nat.succ_le_succ_iff] using hIx i y (by simpa using hy)

def scanFrom (ok : I → O → Bool) : List I → ℕ → List O → Counted (List (I × ℕ))
  | [], _, _ => ⟨[],4⟩
  | x :: xs, j, ys =>
    let stop := seek (ok x) ys
    let k := j+stop.out.1
    let tail := scanFrom ok xs k stop.out.2
    ⟨(x,k) :: tail.out,stop.steps+tail.steps+12⟩

def scan (ok : I → O → Bool) (inputs : List I) (outputs : List O) : Counted (List (I × ℕ)) :=
  scanFrom ok inputs 0 outputs

def RowsSuffix (ok : I → O → Bool) (inputs : List I) (outputs : List O) : Prop :=
  ∀ x ∈ inputs, outputs.Pairwise (fun a b => ok x a = true → ok x b = true)

def ColumnsPrefix (ok : I → O → Bool) (inputs : List I) (outputs : List O) : Prop :=
  inputs.Pairwise (fun x z => ∀ y ∈ outputs, ok z y = true → ok x y = true)

def CorrectEntry (ok : I → O → Bool) (outputs : List O) (x : I) (k : ℕ) : Prop :=
  k ≤ outputs.length ∧ ∀ t y, outputs[t]? = some y → (ok x y = true ↔ k ≤ t)

theorem scanFrom_steps (ok : I → O → Bool) (inputs : List I) (j : ℕ) (ys : List O) :
    (scanFrom ok inputs j ys).steps ≤ 8*ys.length+20*inputs.length+4 := by
  induction inputs generalizing j ys with
  | nil => simp [scanFrom]
  | cons x xs ih =>
    let s := seek (ok x) ys
    have hSeek : s.steps+8*s.out.2.length ≤ 8*ys.length+8 := seek_steps _ _
    have hTail := ih (j+s.out.1) s.out.2
    change s.steps+(scanFrom ok xs (j+s.out.1) s.out.2).steps+12 ≤ 8*ys.length+20*(xs.length+1)+4
    rw [Nat.mul_succ]
    omega

theorem scan_keys (ok : I → O → Bool) (inputs : List I) (j : ℕ) (ys : List O) :
    (scanFrom ok inputs j ys).out.map Prod.fst = inputs := by
  induction inputs generalizing j ys with
  | nil => rfl
  | cons x xs ih => simp [scanFrom,ih]

theorem scanFrom_spec (ok : I → O → Bool) (outputs : List O) (inputs : List I)
    (hRow : RowsSuffix ok inputs outputs) (hColumn : ColumnsPrefix ok inputs outputs)
    (j : ℕ) (hJ : j ≤ outputs.length)
    (hSkip : ∀ x ∈ inputs, ∀ t y, outputs[t]? = some y → t < j → ok x y = false) :
    ∀ r ∈ (scanFrom ok inputs j (outputs.drop j)).out, CorrectEntry ok outputs r.1 r.2 := by
  induction inputs generalizing j with
  | nil => simp [scanFrom]
  | cons x xs ih =>
    let ys := outputs.drop j
    let s := seek (ok x) ys
    let k := j+s.out.1
    have hYs : ys.Pairwise (fun a b => ok x a = true → ok x b = true) :=
      (hRow x (by simp)).sublist (List.drop_sublist _ _)
    obtain ⟨hLen,hDrop,hHere⟩ := seek_spec (ok x) ys hYs
    have hK : k ≤ outputs.length := by
      have hN : s.out.1 ≤ outputs.length-j := by simpa only [s,ys,List.length_drop] using hLen
      simp only [k]
      omega
    have hRemain : s.out.2 = outputs.drop k := by
      simpa only [s,ys,k,List.drop_drop] using hDrop
    have hHead : CorrectEntry ok outputs x k := by
      refine ⟨hK, ?_⟩
      intro t y hy
      by_cases hT : t < j
      · have hFalse := hSkip x (by simp) t y hy hT
        rw [hFalse]
        have hNot : ¬ k ≤ t := by simp only [k]; omega
        simp [hNot]
      · have hJt : j ≤ t := by omega
        have hy' : ys[t-j]? = some y := by
          simpa only [ys,List.getElem?_drop,Nat.add_sub_of_le hJt] using hy
        rw [hHere (t-j) y hy']
        simp only [k, s]
        omega
    have hTailSkip (z : I) (hz : z ∈ xs) (t : ℕ) (y : O)
        (hy : outputs[t]? = some y) (ht : t < k) : ok z y = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hY
      have hX := (List.pairwise_cons.mp hColumn).1 z hz y (List.mem_of_getElem? hy) hY
      exact ht.not_ge ((hHead.2 t y hy).mp hX)
    intro r hr
    change r ∈ (x,k) :: (scanFrom ok xs k s.out.2).out at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hHead
    · rw [hRemain] at hr
      exact ih (fun z hz => hRow z (List.mem_cons_of_mem _ hz)) hColumn.of_cons k hK hTailSkip r hr

theorem scan_spec (ok : I → O → Bool) (inputs : List I) (outputs : List O)
    (hRow : RowsSuffix ok inputs outputs) (hColumn : ColumnsPrefix ok inputs outputs) :
    (scan ok inputs outputs).out.map Prod.fst = inputs ∧
      (∀ r ∈ (scan ok inputs outputs).out, CorrectEntry ok outputs r.1 r.2) ∧
      (scan ok inputs outputs).steps ≤ 8*outputs.length+20*inputs.length+4 := by
  refine ⟨scan_keys ok inputs 0 outputs, ?_, scanFrom_steps ok inputs 0 outputs⟩
  simpa only [scan,List.drop_zero] using
    scanFrom_spec ok outputs inputs hRow hColumn 0 (Nat.zero_le _) (by intro _ _ _ _ _ h; omega)

theorem exact_exit {ok : I → O → Bool} {outputs : List O} {x : I} {k t : ℕ} {y : O}
    (entry : CorrectEntry ok outputs x k) (hAt : outputs[t]? = some y) :
    (∃! path, CliquePrefix.SuffixList.Route outputs.length k t path) ↔ ok x y = true := by
  obtain ⟨ht, _⟩ := List.getElem?_eq_some_iff.mp hAt
  refine ⟨?_, ?_⟩
  · rintro ⟨path,hPath,_⟩
    exact (entry.2 t y hAt).mpr (CliquePrefix.SuffixList.route_iff.mp hPath).1
  · intro h
    exact CliquePrefix.SuffixList.unique_exit ((entry.2 t y hAt).mp h) ht

end ConvexLean.CutSchedule.ChoiceSweep
