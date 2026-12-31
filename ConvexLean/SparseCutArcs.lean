import ConvexLean.SparseCutConnection
import ConvexLean.OfflineStoreBudget

/-! Enumerate the physical auxiliary arcs directly from their stored
    parent lists. The construction charges each stored vertex and arc. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open Cost (Counted)
open DyadicCuts OfflineTimeTree QueryAggregates
open scoped BigOperators

def edgesAt {H : ℕ} (i : CutIndex H) (g : Store) (v : Fin g.size) : List (Port H × Port H) :=
  g[v.val].parents.map fun u => (⟨i,u⟩,⟨i,v.val⟩)

def arcs {H : ℕ} (i : CutIndex H) (g : Store) : Counted (List (Port H × Port H)) :=
  let rows := List.ofFn (edgesAt i g)
  let es := rows.flatten
  ⟨es,14*g.size+10*es.length+4⟩

theorem mem_arcs {H : ℕ} {i : CutIndex H} {g : Store} {u v : Port H} :
    (u,v) ∈ (arcs i g).out ↔ u.cut = i ∧ v.cut = i ∧ Arc g u.id v.id := by
  change (u,v) ∈ (List.ofFn (edgesAt i g)).flatten ↔ _
  rw [List.mem_flatten]
  constructor
  · rintro ⟨row,hRow,hm⟩
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hRow
    obtain ⟨j,hJ,hPair⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hPair
    exact ⟨rfl,rfl,⟨k.isLt,hJ⟩⟩
  · rintro ⟨hU,hV,k,hP⟩
    let vk : Fin g.size := ⟨v.id,k⟩
    refine ⟨edgesAt i g vk,List.mem_ofFn.mpr ⟨vk,rfl⟩,List.mem_map.mpr ⟨u.id,hP,?_⟩⟩
    exact Prod.ext (by cases u; simp_all) (by cases v; simp_all [vk])

theorem arcs_length {H : ℕ} (i : CutIndex H) {g : Store} (h : VisibleTotals.Binary g) :
    (arcs i g).out.length ≤ 2*g.size := by
  change (List.ofFn (edgesAt i g)).flatten.length ≤ _
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin g.size, 2 := Finset.sum_le_sum (fun v _ => by simpa [edgesAt] using h v.val v.isLt)
    _ = _ := by simp [Nat.mul_comm]

theorem arcs_steps {H : ℕ} (i : CutIndex H) {g : Store} (h : VisibleTotals.Binary g) :
    (arcs i g).steps ≤ 34*g.size+4 := by
  have hs := arcs_length i h
  change 14*g.size+10*(arcs i g).out.length+4 ≤ _
  omega

theorem runCut_shape (A : Arrays) :
    VisibleTotals.Binary (runCut A).out.store ∧ (runCut A).out.store.size ≤ (runCut A).steps := by
  let t := (cutPlan A).out
  let s := firstRuntime t (padHeight A.side)
  have hS : VisibleTotals.Binary s.store := by
    intro i hi
    simp [s,firstRuntime] at hi
  have h := visit_store_budget t s hS
  change VisibleTotals.Binary (runCut A).out.store ∧
    (runCut A).out.store.size ≤ s.store.size + (visit t s).steps at h
  have hZero : s.store.size = 0 := rfl
  have hVisit : (visit t s).steps ≤ (runCut A).steps := by
    change (visit t s).steps ≤ (program A).steps + 4*(program A).out.length + (cutPlan A).steps +
      16*2^padHeight A.side + (visit t s).steps
    omega
  exact ⟨h.1,(by simpa only [hZero,Nat.zero_add] using h.2 : (runCut A).out.store.size ≤ (visit t s).steps).trans hVisit⟩

def allArcs {H : ℕ} : List (Result H) → Counted (List (Port H × Port H))
  | [] => ⟨[],4⟩
  | r :: rs =>
    let head := arcs r.cut r.runtime.store
    let tail := allArcs rs
    ⟨head.out ++ tail.out,head.steps+tail.steps+4*head.out.length+4⟩

theorem allArcs_mem {H : ℕ} {rs : List (Result H)} {u v : Port H} :
    (u,v) ∈ (allArcs rs).out ↔ ∃ r ∈ rs, u.cut = r.cut ∧ v.cut = r.cut ∧ Arc r.runtime.store u.id v.id := by
  induction rs with
  | nil => simp [allArcs]
  | cons r rs ih =>
    simp only [allArcs,List.mem_append,mem_arcs,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨r',hR,h⟩)
      · exact ⟨r,Or.inl rfl,h⟩
      · exact ⟨r',Or.inr hR,h⟩
    · rintro ⟨r',rfl | h,hArc⟩
      · exact Or.inl hArc
      · exact Or.inr ⟨r',h,hArc⟩

theorem global_arcs {H : ℕ} (tables : CutIndex H → Arrays) {u v : Port H} :
    (u,v) ∈ (allArcs (run tables (VisibleHierarchy.cutList H)).out).out ↔ aux tables u v := by
  rw [allArcs_mem]
  constructor
  · rintro ⟨r,hr,hu,hv,he⟩
    rw [(run_mem tables |>.mp hr).2,← hv] at he
    exact ⟨hu.trans hv.symm,he⟩
  · rintro ⟨hCut,hA⟩
    have h : (⟨v.cut,(runCut (tables v.cut)).out⟩ : Result H) ∈
        (run tables (VisibleHierarchy.cutList H)).out :=
      (run_mem tables).mpr ⟨VisibleHierarchy.cutList_mem _,rfl⟩
    exact ⟨_,h,hCut,rfl,hA⟩

theorem allArcs_steps {H : ℕ} (tables : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    (allArcs (run tables cuts).out).steps ≤
      42*(cuts.map fun i => (runCut (tables i)).steps).sum + 8*cuts.length+4 := by
  induction cuts with
  | nil => rfl
  | cons i is ih =>
    have h := runCut_shape (tables i)
    have ha := arcs_steps i h.1
    have hb := arcs_length i h.1
    simp only [run,allArcs,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ] at *
    omega

end ConvexLean.CutSchedule.SparseCutRuns
