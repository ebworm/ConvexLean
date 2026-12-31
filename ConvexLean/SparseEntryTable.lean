import ConvexLean.SparseCutChoices
import ConvexLean.SparsePortOffsets

/-! Build the dense first-entry table with one shared-cursor scan per
    vertex and one constant-address update per retained input port. -/

namespace ConvexLean.CutSchedule.SparseEntryTable

open Cost (Counted)
open DyadicCuts SparseCutRuns SparseCutChoices SparsePortOffsets OfflineTimeTree
open scoped BigOperators

variable {n H : ℕ}

abbrev Row (H : ℕ) := AtVertex H × ℕ

def rows (lists : Lists H) (n : ℕ) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) : Counted (List (Row H)) :=
  let scans := List.ofFn fun v : Fin n => runAt lists v keepIn keepOut test inRep outRep
  let entries := (scans.map Counted.out).flatten
  ⟨entries,(scans.map Counted.steps).sum+8*entries.length+8*n+8⟩

theorem mem_rows (lists : Lists H) (n : ℕ) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) {p : Row H} :
    p ∈ (rows lists n keepIn keepOut test inRep outRep).out ↔
      ∃ v : Fin n, p ∈ (runAt lists v keepIn keepOut test inRep outRep).out := by
  simp only [rows,List.mem_flatten,List.map_ofFn,List.mem_ofFn]
  constructor
  · rintro ⟨r,⟨v,rfl⟩,hr⟩
    exact ⟨v,hr⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,⟨v,rfl⟩,hv⟩

def scatter (layout : Layout) : List (Row H) → Array (Option ℕ) → Counted (Array (Option ℕ))
  | [], a => ⟨a,4⟩
  | (p,k) :: rs, a =>
    let tail := scatter layout rs a
    let updated := match address layout p.port with
      | none => tail.out
      | some j => tail.out.setIfInBounds j (some k)
    ⟨updated,tail.steps+20⟩

theorem scatter_size (layout : Layout) (rows : List (Row H)) (a : Array (Option ℕ)) :
    (scatter layout rows a).out.size = a.size := by
  induction rows with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨p,k⟩ := row
    cases he : address layout p.port <;> simp [scatter,he,ih]

theorem scatter_steps (layout : Layout) (rows : List (Row H)) (a : Array (Option ℕ)) :
    (scatter layout rows a).steps = 20*rows.length+4 := by
  induction rows with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨p,k⟩ := row
    simp only [scatter,ih,List.length_cons,Nat.mul_succ]

private theorem getD_update (a : Array (Option ℕ)) {i j k : ℕ} (hj : j < a.size) :
    (a.setIfInBounds i (some k)).getD j none = if i = j then some k else a.getD j none := by
  have hJ : j < (a.setIfInBounds i (some k)).size := by simpa using hj
  rw [← Array.getElem_eq_getD (h := hJ), Array.getElem_setIfInBounds, ← Array.getElem_eq_getD (h := hj)]

theorem scatter_lookup (layout : Layout) (rows : List (Row H)) (a : Array (Option ℕ))
    {j k : ℕ} (hj : j < a.size)
    (hExists : ∃ r ∈ rows, address layout r.1.port = some j)
    (hSame : ∀ r ∈ rows, address layout r.1.port = some j → r.2 = k) :
    (scatter layout rows a).out.getD j none = some k := by
  induction rows with
  | nil => simp at hExists
  | cons row rs ih =>
    obtain ⟨p,t⟩ := row
    let tail := scatter layout rs a
    have hj' : j < tail.out.size := by simpa [tail,scatter_size] using hj
    have hTailSame (r : Row H) (hr : r ∈ rs) := hSame r (List.mem_cons_of_mem _ hr)
    cases he : address layout p.port with
    | none =>
      simp only [scatter,he]
      apply ih
      · obtain ⟨r,hR,hJ⟩ := hExists
        rcases List.mem_cons.mp hR with rfl | hR
        · simp [he] at hJ
        · exact ⟨r,hR,hJ⟩
      · exact hTailSame
    | some i =>
      simp only [scatter,he]
      change (tail.out.setIfInBounds i (some t)).getD j none = _
      rw [getD_update _ hj']
      by_cases hI : i = j
      · rw [ite_eq_left hI]
        exact congrArg some (hSame (p,t) (by simp) (he.trans (congrArg some hI)))
      · rw [ite_eq_right hI]
        apply ih
        · obtain ⟨r,hR,hJ⟩ := hExists
          rcases List.mem_cons.mp hR with rfl | hR
          · exact (hI (Option.some.inj (he.symm.trans hJ))).elim
          · exact ⟨r,hR,hJ⟩
        · exact hTailSame

def build (layout : Layout) (lists : Lists H) (n : ℕ)
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Bool)
    (inRep outRep : AtVertex H → Fin n) : Counted (Array (Option ℕ)) :=
  let gathered := rows lists n keepIn keepOut test inRep outRep
  let results := scatter layout gathered.out (Array.replicate layout.total none)
  ⟨results.out,gathered.steps+results.steps+4*layout.total+4⟩

def lookup (layout : Layout) (entries : Array (Option ℕ)) (_ : ℕ) (p : Port H) : Option ℕ :=
  (address layout p).bind fun j => entries.getD j none

theorem lookup_of_row {runs : List (Result H)} {lists : Lists H}
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Bool)
    (inRep outRep : AtVertex H → Fin n) {p : AtVertex H} {k j v : ℕ}
    (hp : (p,k) ∈ (rows lists n keepIn keepOut test inRep outRep).out)
    (hj : address (SparsePortOffsets.build runs).out p.port = some j)
    (hUnique : ∀ r ∈ (rows lists n keepIn keepOut test inRep outRep).out, r.1.port = p.port → r.2 = k) :
    lookup (SparsePortOffsets.build runs).out
      (build (SparsePortOffsets.build runs).out lists n keepIn keepOut test inRep outRep).out v p.port = some k := by
  let layout := (SparsePortOffsets.build runs).out
  let gathered := rows lists n keepIn keepOut test inRep outRep
  have hJ : j < (Array.replicate layout.total (none : Option ℕ)).size := by
    simpa using build_address_valid hj
  have h := scatter_lookup layout gathered.out (Array.replicate layout.total none) hJ ⟨(p,k),hp,hj⟩
    (fun r hr hR => hUnique r hr (build_address_injective hR hj))
  change (address layout p.port).bind (fun i =>
    (scatter layout gathered.out (Array.replicate layout.total none)).out.getD i none) = some k
  rw [hj]
  exact h

private theorem row_price (lists : Lists H) (v : Fin n) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) :
    (runAt lists v keepIn keepOut test inRep outRep).steps ≤
      12*(lists.leftPorts.getD v.val []).length+24*(lists.rightPorts.getD v.val []).length+8 := by
  let rawI := lists.rightPorts.getD v.val []
  let rawO := lists.leftPorts.getD v.val []
  let is := rawI.filter keepIn
  let os := rawO.filter keepOut
  have hSteps := ChoiceSweep.scanFrom_steps (fun p q => test (inRep p) (outRep q)) is 0 os
  have hI : is.length ≤ rawI.length := List.length_filter_le _ _
  have hO : os.length ≤ rawO.length := List.length_filter_le _ _
  change (run test inRep outRep is os).steps ≤ _ at hSteps
  change 4*rawI.length+4*rawO.length+(run test inRep outRep is os).steps+4 ≤ 12*rawO.length+24*rawI.length+8
  omega

theorem row_keys (lists : Lists H) (v : Fin n) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) :
    (runAt lists v keepIn keepOut test inRep outRep).out.map Prod.fst =
      (lists.rightPorts.getD v.val []).filter keepIn :=
  ChoiceSweep.scan_keys _ _ _ _

def volume {H : ℕ} (n : ℕ) (lists : Array (List (AtVertex H))) : ℕ :=
  ∑ v : Fin n, (lists.getD v.val []).length

theorem rows_length (lists : Lists H) (n : ℕ) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) :
    (rows lists n keepIn keepOut test inRep outRep).out.length ≤ volume n lists.rightPorts := by
  unfold volume
  simp only [rows,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_le_sum
  intro v _
  rw [← List.length_map (f := Prod.fst),row_keys]
  exact List.length_filter_le _ _

theorem rows_steps (lists : Lists H) (n : ℕ) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) :
    (rows lists n keepIn keepOut test inRep outRep).steps ≤
      12*volume n lists.leftPorts+32*volume n lists.rightPorts+16*n+8 := by
  have hLen := rows_length lists n keepIn keepOut test inRep outRep
  have hSum : (∑ v : Fin n, (runAt lists v keepIn keepOut test inRep outRep).steps) ≤
      ∑ v : Fin n, (12*(lists.leftPorts.getD v.val []).length +
                    24*(lists.rightPorts.getD v.val []).length+8) :=
    Finset.sum_le_sum fun v _ => row_price lists v keepIn keepOut test inRep outRep
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,volume,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at *
  simp only [rows,List.map_ofFn,List.sum_ofFn,Function.comp_apply] at hLen ⊢
  omega

theorem build_steps (layout : Layout) (lists : Lists H) (n : ℕ)
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Bool)
    (inRep outRep : AtVertex H → Fin n) :
    (build layout lists n keepIn keepOut test inRep outRep).steps ≤
      12*volume n lists.leftPorts+52*volume n lists.rightPorts+16*n+4*layout.total+16 := by
  have hRows := rows_steps lists n keepIn keepOut test inRep outRep
  have hLen := rows_length lists n keepIn keepOut test inRep outRep
  simp only [build,scatter_steps]
  omega

private theorem bucket_volume {A : Type*} (n : ℕ) (vertex : A → ℕ) (xs : List A) :
    (∑ v : Fin n, ((bucket n vertex xs).out.getD v.val []).length) ≤ xs.length := by
  classical
  let good := xs.filter fun x => decide (vertex x < n)
  have hGood : ∀ x ∈ good, vertex x < n := fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  have hArrange := (arrange_perm n vertex good hGood).length_eq
  rw [arrange_out,List.length_flatten,List.map_ofFn,List.sum_ofFn] at hArrange
  simp only [Function.comp_apply] at hArrange
  have hSame (v : Fin n) :
      xs.filter (fun x => decide (vertex x = v.val)) =
        good.filter (fun x => decide (vertex x = v.val)) := by
    simp only [good,List.filter_filter]
    apply List.filter_congr
    intro x hx
    by_cases h : vertex x = v.val
    · simp [h,v.isLt]
    · simp [h]
  have hSum : ∑ v : Fin n, ((bucket n vertex xs).out.getD v.val []).length =
      ∑ v : Fin n, (good.filter fun x => decide (vertex x = v.val)).length := by
    apply Finset.sum_congr rfl
    intro v _
    rw [bucket_get n vertex xs v.isLt,hSame v]
  rw [hSum,hArrange]
  exact List.length_filter_le _ _

theorem prepared_volumes {H : ℕ} (n : ℕ) (tables : CutIndex H → Arrays) :
    let raw := SparseCutRuns.prepare n tables
    volume n raw.out.2.leftPorts ≤ totalRecords raw.out.1 ∧
      volume n raw.out.2.rightPorts ≤ totalRecords raw.out.1 := by
  intro raw
  have hO := (bucket_volume n AtVertex.vertex (outgoing raw.out.1)).trans (outgoing_length raw.out.1)
  have hI := (bucket_volume n AtVertex.vertex (incoming raw.out.1)).trans (incoming_length raw.out.1)
  exact ⟨hO,hI⟩

end ConvexLean.CutSchedule.SparseEntryTable
