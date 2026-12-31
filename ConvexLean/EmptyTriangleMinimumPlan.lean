import ConvexLean.EmptyTriangleQueueFuel
import ConvexLean.EmptyTriangleClockwiseCounter

namespace ConvexLean.EmptyTriangleMinimum

open Cost (Counted)
open EmptyTriangleDualRanks (ComparisonData DualRows prepareRow prepareRow_rate rankTurn anchorInput)
open EmptyTriangleQueues (reportsNeeded reportsNeeded_edges tryReports tryReports_exact initial_mass_le)
open EmptyTriangleQueueGeometry (anchoredEmptyPairs report_anchor_rate)
open EmptyTriangleSparseLayer (emptyTriangles all_anchor_triangles_eq)

variable {n : Nat} {P : Input n}

abbrev Rows (n : Nat) := Fin n → List (Fin n)

def rowWork (d : ComparisonData P) (rows : Rows n) (p : Fin n) : Nat :=
  reportsNeeded (rankTurn d (prepareRow d p (rows p)).out)

def totalWork (d : ComparisonData P) (rows : Rows n) (anchors : List (Fin n)) : Nat :=
  (anchors.map (rowWork d rows)).sum

/-- Walk only the report prefix needed to determine which branch meets
    the target work bound. The remaining fuel is shared across anchors. -/
def scanPlan (d : ComparisonData P) (rows : Rows n) : List (Fin n) → Nat → Counted Bool
  | [],_ => ⟨true,4⟩
  | p::rest,fuel =>
    let prepared := prepareRow d p (rows p)
    let trial := tryReports (rankTurn d prepared.out) fuel
    match trial.out with
    | none => ⟨false,prepared.steps+trial.steps+8⟩
    | some used =>
      let later := scanPlan d rows rest (fuel-used)
      ⟨later.out,prepared.steps+trial.steps+later.steps+8⟩

theorem scanPlan_spec (d : ComparisonData P) (rows : Rows n) (anchors : List (Fin n)) (fuel : Nat) :
    (scanPlan d rows anchors fuel).out = decide (totalWork d rows anchors ≤ fuel) := by
  induction anchors generalizing fuel with
  | nil => simp [scanPlan,totalWork]
  | cons p rest ih =>
    have hTrial := (tryReports_exact (rankTurn d (prepareRow d p (rows p)).out) fuel).1
    change (tryReports (rankTurn d (prepareRow d p (rows p)).out) fuel).out =
      (if rowWork d rows p ≤ fuel then some (rowWork d rows p) else none) at hTrial
    rw [scanPlan]
    simp only [hTrial,totalWork,List.map_cons,List.sum_cons]
    by_cases hp : rowWork d rows p ≤ fuel
    · simp only [ite_eq_left hp]
      rw [ih]
      have he : (totalWork d rows rest ≤ fuel-rowWork d rows p) ↔ (rowWork d rows p + totalWork d rows rest ≤ fuel) := by omega
      change decide (totalWork d rows rest ≤ fuel-rowWork d rows p) = decide (rowWork d rows p + totalWork d rows rest ≤ fuel)
      by_cases h : totalWork d rows rest ≤ fuel-rowWork d rows p
      · simp [h,he.mp h]
      · have hNo : ¬ rowWork d rows p + totalWork d rows rest ≤ fuel := fun hn => h (he.mpr hn)
        simp [h,hNo]
    · have he : ¬ rowWork d rows p + totalWork d rows rest ≤ fuel := by omega
      simp only [ite_eq_right hp]
      change false = decide (rowWork d rows p + totalWork d rows rest ≤ fuel)
      simp [he]

private theorem min_sub_add (fuel first tail : Nat) (h : first ≤ fuel) :
    first+min (fuel-first) tail = min fuel (first+tail) := by
  by_cases ht : tail ≤ fuel-first
  · rw [Nat.min_eq_right ht,Nat.min_eq_right (by omega : first+tail ≤ fuel)]
  · rw [Nat.min_eq_left (by omega : fuel-first ≤ tail),Nat.min_eq_left (by omega : fuel ≤ first+tail)]
    omega

theorem scanPlan_rate (d : ComparisonData P) (rows : Rows n) (anchors : List (Fin n)) (fuel : Nat)
    (hRows : ∀ p, (rows p).length ≤ n) (hSize : ∀ p, (prepareRow d p (rows p)).out.size ≤ n) :
    (scanPlan d rows anchors fuel).steps ≤ 64*min fuel (totalWork d rows anchors)+(88*n+60)*anchors.length+4 := by
  induction anchors generalizing fuel with
  | nil => simp [scanPlan,totalWork]
  | cons p rest ih =>
    let turn := rankTurn d (prepareRow d p (rows p)).out
    let first := rowWork d rows p
    let tail := totalWork d rows rest
    have hPrep := (prepareRow_rate d p (rows p)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 (hRows p)) 12)
    obtain ⟨hTrial,hWork⟩ := tryReports_exact turn fuel
    change (tryReports turn fuel).out = (if first ≤ fuel then some first else none) at hTrial
    change (tryReports turn fuel).steps = 64*min fuel first+64*(prepareRow d p (rows p)).out.size+40 at hWork
    have hTotal : totalWork d rows (p::rest) = first+tail := rfl
    rw [hTotal,List.length_cons,Nat.mul_succ]
    change (match (tryReports turn fuel).out with
      | none => Counted.mk false ((prepareRow d p (rows p)).steps+(tryReports turn fuel).steps+8)
      | some used => Counted.mk (scanPlan d rows rest (fuel-used)).out
          ((prepareRow d p (rows p)).steps+(tryReports turn fuel).steps+(scanPlan d rows rest (fuel-used)).steps+8)).steps ≤ _
    rw [hTrial]
    by_cases hp : first ≤ fuel
    · simp only [ite_eq_left hp]
      have hLater := ih (fuel-first)
      change (scanPlan d rows rest (fuel-first)).steps ≤ 64*min (fuel-first) tail+(88*n+60)*rest.length+4 at hLater
      rw [← min_sub_add _ _ _ hp]
      rw [Nat.min_eq_right hp] at hWork
      have hz := hSize p
      change (prepareRow d p (rows p)).steps+(tryReports turn fuel).steps+(scanPlan d rows rest (fuel-first)).steps+8 ≤ _
      omega
    · simp only [ite_eq_right hp]
      rw [Nat.min_eq_left (by omega : fuel ≤ first+tail)]
      rw [Nat.min_eq_left (by omega : fuel ≤ first)] at hWork
      have hz := hSize p
      change (prepareRow d p (rows p)).steps+(tryReports turn fuel).steps+8 ≤ _
      omega

theorem dualRow_length_le (D : DualRows P) (p : Fin n) : (D.row p).length ≤ n := by
  have hNd : (D.row p).Nodup := (D.ordered p).imp fun h he => h.ne (congrArg (slope (P.pt p) ∘ P.pt) he)
  rw [← List.toFinset_card_of_nodup hNd]
  simpa using Finset.card_le_univ (D.row p).toFinset

theorem preparedSize_le (d : ComparisonData P) (D : DualRows P) (p : Fin n) : (prepareRow d p (D.row p)).out.size ≤ n := by
  let A := anchorInput d D p
  have h := Fintype.card_le_of_injective (fun i : Fin A.size => (A.vertex i).val)
    (fun i j he => A.vertex.injective (Subtype.ext he))
  change (anchorInput d D p).size ≤ n
  simpa only [A,Fintype.card_fin] using h

theorem totalWork_triangles (d : ComparisonData P) (D : DualRows P)
    (hGP : Projection.GeneralPosition P) (hx : Function.Injective fun i => (P.pt i).1) :
    let work := totalWork d D.row (List.finRange n)
    work ≤ 2*(emptyTriangles P).card ∧ 2*(emptyTriangles P).card ≤ work+n*n := by
  classical
  let A := anchorInput d D
  let tri (p : Fin n) := (anchoredEmptyPairs P p (A p).vertex).card
  let work (p : Fin n) := rowWork d D.row p
  have hRow (p : Fin n) : work p ≤ 2*tri p ∧ 2*tri p ≤ work p+n := by
    have hCost := reportsNeeded_edges (A p).turn
    have hLength := (report_anchor_rate P p hGP (A p).vertex (A p).ranked (A p).turn (A p).turn_correct).1
    rw [hLength] at hCost
    have hMass := initial_mass_le (A p).size
    have hSize : (A p).size ≤ n := preparedSize_le d D p
    change work p+EmptyTriangleQueues.mass (EmptyTriangleQueues.initial (A p).size) = 2*tri p at hCost
    omega
  have hSum1 := Finset.sum_le_sum (s := Finset.univ) (fun p _ => (hRow p).1)
  have hSum2 := Finset.sum_le_sum (s := Finset.univ) (fun p _ => (hRow p).2)
  have hT := all_anchor_triangles_eq A hGP hx
  have hAll : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by ext i; simp
  have hWork : totalWork d D.row (List.finRange n) = ∑ p : Fin n, work p := by
    change ((List.finRange n).map work).sum = _
    rw [← List.sum_toFinset _ (List.nodup_finRange n),hAll]
  rw [← Finset.mul_sum,hT,← hWork] at hSum1
  rw [← Finset.mul_sum,hT,Finset.sum_add_distrib,← hWork,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hSum2
  exact ⟨hSum1,hSum2⟩

end ConvexLean.EmptyTriangleMinimum
