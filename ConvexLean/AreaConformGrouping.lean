import ConvexLean.AreaConformRanks
import ConvexLean.Directions

/-! Sort mesh endpoints once, then group by supporting line and by position. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open scoped Classical

noncomputable section

def SupportingLine.key : SupportingLine → ℕ ×ₗ (ℝ ×ₗ ℝ)
  | .vertical x => toLex (0, toLex (x, 0))
  | .graph m b => toLex (1, toLex (m, b))

theorem SupportingLine.key_injective : Function.Injective SupportingLine.key := by
  intro a b h
  cases a <;> cases b <;> simpa [SupportingLine.key] using h

structure SideEndpoint where
  line : SupportingLine
  parameter : ℝ
  side : ℕ
  start : Bool

def SideEndpoint.key (x : SideEndpoint) : (ℕ ×ₗ (ℝ ×ₗ ℝ)) ×ₗ ℝ :=
  toLex (x.line.key, x.parameter)

private def endpointLE (a b : SideEndpoint) : Bool := decide (a.key ≤ b.key)

def groupSideEndpoints (ends : List SideEndpoint) : Counted (List (List (List SideEndpoint))) :=
  let sorted := Cost.sort endpointLE 32 ends
  let byLine := Directions.groupByKey (fun e => e.line.key) sorted.out
  let grouped := byLine.map (Directions.groupByKey SideEndpoint.parameter)
  ⟨grouped, sorted.steps + 32 * ends.length + 12⟩

theorem groupSideEndpoints_steps (ends : List SideEndpoint) :
    (groupSideEndpoints ends).steps ≤ (128 * (ends.length.log2 + 2)) * max 1 ends.length + 32 * ends.length + 12 := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (Cost.sort_steps_log endpointLE 32 ends) _) _

theorem groupSideEndpoints_verified (ends : List SideEndpoint) :
    let out := (groupSideEndpoints ends).out
    (out.flatMap List.flatten).Perm ends ∧
    Directions.Grouped (fun e : SideEndpoint => e.line.key) (out.map List.flatten) ∧
    ∀ row ∈ out, Directions.Grouped SideEndpoint.parameter row := by
  let sorted := Cost.sort endpointLE 32 ends
  let byLine := Directions.groupByKey (fun e => e.line.key) sorted.out
  have hOrder : sorted.out.Pairwise (fun a b => a.key ≤ b.key) := by
    apply (Cost.sort_pairwise endpointLE 32 ends ?_ ?_).imp
    · intro a b hab
      exact (of_decide_eq_true hab : a.key ≤ b.key)
    · intro a b c ha hb
      exact decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb) : a.key ≤ c.key)
    · intro a b
      rcases le_total a.key b.key with h | h <;> simp [endpointLE, h]
  have hLine : Directions.Grouped (fun e : SideEndpoint => e.line.key) byLine :=
    Directions.groupByKey_grouped _ _ (hOrder.imp fun h => (Prod.Lex.toLex_le_toLex'.mp h).1)
  have hFlatten : (byLine.map (Directions.groupByKey SideEndpoint.parameter)).map List.flatten = byLine := by
    simp only [List.map_map, Function.comp_def, Directions.flatten_groupByKey, List.map_id_fun', id_eq]
  refine ⟨?_, ?_, ?_⟩
  · change ((byLine.map (Directions.groupByKey SideEndpoint.parameter)).flatMap List.flatten).Perm ends
    rw [List.flatMap_def, hFlatten]
    simpa only [byLine, Directions.flatten_groupByKey] using Cost.sort_perm endpointLE 32 ends
  · change Directions.Grouped _ ((byLine.map (Directions.groupByKey SideEndpoint.parameter)).map List.flatten)
    rwa [hFlatten]
  · intro row hRow
    obtain ⟨xs, hXs, rfl⟩ := List.mem_map.mp hRow
    apply Directions.groupByKey_grouped
    have hSub := List.sublist_flatten_of_mem hXs
    have hLocal := hOrder.sublist (show xs.Sublist sorted.out from by simpa only [byLine, Directions.flatten_groupByKey] using hSub)
    apply List.Pairwise.imp_of_mem _ hLocal
    intro a b ha hb hAB
    exact (Prod.Lex.toLex_le_toLex'.mp hAB).2 (hLine.homogeneous xs hXs a ha b hb)

private def tagEndpointRows : ℕ → List (List SideEndpoint) → List (SideEndpoint × ℕ)
  | _, [] => []
  | rank, xs :: rows => xs.map (fun x => (x, rank)) ++ tagEndpointRows (rank + 1) rows

private def breakpoint (xs : List SideEndpoint) : ℝ := (xs.head?.map SideEndpoint.parameter).getD 0

def rankEndpointRows (rows : List (List SideEndpoint)) : Counted (List ℝ × List (SideEndpoint × ℕ)) :=
  ⟨(rows.map breakpoint, tagEndpointRows 0 rows), 12 * rows.length + 8 * rows.flatten.length + 4⟩

private theorem tagEndpointRows_mem (rows : List (List SideEndpoint)) (base j : ℕ) (hj : j < rows.length)
    (e : SideEndpoint) (he : e ∈ rows[j]) : (e, base + j) ∈ tagEndpointRows base rows := by
  induction rows generalizing base j with
  | nil => simp at hj
  | cons row rest ih =>
    cases j with
    | zero => exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    | succ j =>
      apply List.mem_append_right
      have hNext := ih (base + 1) j (by simp only [List.length_cons] at hj; omega) he
      rwa [show (base + 1) + j = base + (j + 1) by omega] at hNext

theorem rankEndpointRows_read (rows : List (List SideEndpoint)) (grouped : Directions.Grouped SideEndpoint.parameter rows)
    (j : Fin rows.length) (e : SideEndpoint) (he : e ∈ rows[j.val]) :
    (e, j.val) ∈ (rankEndpointRows rows).out.2 ∧
      ((rankEndpointRows rows).out.1)[j.val]'(by simpa [rankEndpointRows] using j.isLt) = e.parameter := by
  refine ⟨by simpa only [rankEndpointRows, Nat.zero_add] using tagEndpointRows_mem rows 0 j.val j.isLt e he, ?_⟩
  simp only [rankEndpointRows, List.getElem_map]
  cases h : rows[j.val] with
  | nil => simp [h] at he
  | cons a rest =>
    have ha : a ∈ rows[j.val] := by rw [h]; simp
    simpa only [breakpoint, h, List.head?_cons, Option.map_some, Option.getD_some] using
      grouped.homogeneous _ (List.getElem_mem j.isLt) a ha e he

end
end ConvexLean.AreaPointLocation
