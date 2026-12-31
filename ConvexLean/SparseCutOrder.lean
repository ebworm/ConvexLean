import ConvexLean.CutOutputOrder
import ConvexLean.SparseCutRuns

/-! The per-vertex registry preserves chronological departures and
    reversed chronological arrivals within each cut. -/

namespace ConvexLean.CutSchedule.SparseCutOrder

open DyadicCuts DyadicCuts.CutOutputOrder SparseCutRuns OfflineTimeTree

def outputKey {H : ℕ} (p : AtVertex H) : PortKey :=
  outKey (some (p.port.cut, (p.op.position : WithBot ℕ)))

def inputKey {H : ℕ} (p : AtVertex H) : PortKey :=
  inKey (some (p.port.cut, some p.op))

def QueryOrder (a b : Operation) : Prop :=
  ∀ y alo ahi blo bhi, a = .query y alo ahi → b = .query y blo bhi → bhi ≤ alo

private theorem row_query_order (A : Arrays) (y : ℕ) (es : List Event) :
    (row A y es).Pairwise QueryOrder := by
  unfold row
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · apply List.pairwise_of_forall_mem_list
    intro a ha b _ _ _ _ _ _ hA _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    cases hA
  · apply List.pairwise_of_forall_mem_list
    intro a ha b _ _ _ _ _ _ hA _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    cases hA
  · intro a ha b _ _ _ _ _ _ hA _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    cases hA
  · cases hg : A.g y with
    | none => exact .nil
    | some last =>
      apply (partition_right_to_left y (last+1) (keysOf .split es)).imp
      intro a b h _ _ _ _ _ hA hB
      subst a b
      exact h
  · intro a ha b _ _ _ _ _ _ hA _
    rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha <;> cases hA

theorem program_query_order (A : Arrays) : (program A).out.Pairwise QueryOrder := by
  change (List.ofFn fun y : Fin A.side => row A y.val (eventsAt A y.val)).flatten.Pairwise _
  rw [List.pairwise_flatten]
  constructor
  · intro r hr
    obtain ⟨y,rfl⟩ := List.mem_ofFn.mp hr
    exact row_query_order A y _
  · rw [List.pairwise_ofFn]
    intro x z hxz a ha b hb y alo ahi blo bhi hA hB
    have hX : a.position = (x : Nat) := row_position _ _ _ ha
    have hZ : b.position = (z : Nat) := row_position _ _ _ hb
    rw [hA] at hX
    rw [hB] at hZ
    exact (Fin.ne_of_lt hxz (Fin.ext (hX.symm.trans hZ))).elim

private theorem run_cut_map {H : ℕ} (tables : CutIndex H → Arrays) (cuts : List (CutIndex H)) :
    (run tables cuts).out = cuts.map fun i => ⟨i,(runCut (tables i)).out⟩ := by
  induction cuts with
  | nil => rfl
  | cons i is ih => simp [run, ih]

private theorem cutList_height (H : ℕ) :
    (VisibleHierarchy.cutList H).Pairwise (fun i j => i.1.val ≤ j.1.val) := by
  rw [VisibleHierarchy.cutList,List.flatMap_def,List.pairwise_flatten]
  constructor
  · intro row hr
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hr
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list (fun _ _ _ _ => Nat.le_refl _)
  · rw [List.pairwise_map]
    apply (List.pairwise_le_finRange H).imp
    intro h k hLe i hi j hj
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    exact hLe

private theorem cut_equal_at_level {H : ℕ} {i j : CutIndex H} {x : ℕ}
    (hi : base i ≤ x ∧ x < base i+side i+side i)
    (hj : base j ≤ x ∧ x < base j+side j+side j)
    (hh : i.1.val = j.1.val) : i = j := by
  have hB : base i = base j := (VisibleReach.base_eq i hi).symm.trans (by
    rw [hh]
    exact VisibleReach.base_eq j hj)
  obtain ⟨a,p⟩ := i
  obtain ⟨b,q⟩ := j
  have he : a = b := Fin.ext hh
  subst b
  have hMul : (2*p.val)*2^a.val = (2*q.val)*2^a.val := hB
  have hn := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hMul
  have hpq : p = q := Fin.ext (by omega)
  cases hpq
  rfl

private theorem output_provenance {H : ℕ} {i : CutIndex H} {record : Operation × Option ℕ}
    {p : AtVertex H} (h : output i record = some p) :
    ∃ y x id initial, record = (.write y x initial,some id) ∧ p = ⟨base i+x,⟨i,id⟩,.write y x initial⟩ := by
  obtain ⟨op,id⟩ := record
  cases op with
  | query => simp [output] at h
  | write y x first =>
    cases id with
    | none => simp [output] at h
    | some id => exact ⟨y,x,id,first,rfl,(Option.some.inj h).symm⟩

private theorem input_provenance {H : ℕ} {i : CutIndex H} {record : Operation × Option ℕ}
    {p : AtVertex H} (h : input i record = some p) :
    ∃ y lo hi id, record = (.query y lo hi,some id) ∧ p = ⟨base i+side i+y,⟨i,id⟩,.query y lo hi⟩ := by
  obtain ⟨op,id⟩ := record
  cases op with
  | write => simp [input] at h
  | query y lo hi =>
    cases id with
    | none => simp [input] at h
    | some id => exact ⟨y,lo,hi,id,rfl,(Option.some.inj h).symm⟩

private theorem runsByHeight {H : ℕ} (tables : CutIndex H → Arrays) :
    ((run tables (VisibleHierarchy.cutList H)).out).Pairwise
      (fun a b => a.cut.1.val ≤ b.cut.1.val ∧ a.cut ≠ b.cut) := by
  rw [run_cut_map,List.pairwise_map]
  exact (cutList_height H).and (VisibleHierarchy.cutList_nodup H)

private theorem write_bounded {A : Arrays} {y x : ℕ} {flag : Bool}
    (h : Operation.write y x flag ∈ (program A).out) : x < A.side :=
  (raw_bounded (raw_mem.mpr (write_generated h))).2

private theorem run_op_mem {H : ℕ} (tables : CutIndex H → Arrays) {cuts : List (CutIndex H)} {r : Result H}
    (hr : r ∈ (run tables cuts).out)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    {rec : Operation × Option ℕ} (h : rec ∈ r.runtime.records) :
    rec.1 ∈ (program (tables r.cut)).out := by
  have he := (run_mem tables |>.mp hr).2
  have hm := List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mpr h)
  rwa [he, runCut_trace (tables r.cut) (hG r.cut)] at hm

private theorem outgoing_order {H : ℕ} (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    (outgoing (run tables (VisibleHierarchy.cutList H)).out).Pairwise
      (fun a b => a.vertex = b.vertex → NoLater (outputKey a) (outputKey b)) := by
  rw [outgoing,List.flatMap_def,List.pairwise_flatten]
  constructor
  · intro block hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have he := (run_mem tables |>.mp hr).2
    have hOps : r.runtime.records.reverse.map Prod.fst = (program (tables r.cut)).out := by
      rw [he,runCut_trace (tables r.cut) (hG r.cut)]
    have hF : (r.runtime.records.reverse.map Prod.fst).Pairwise (fun a b => a.position ≤ b.position) := by
      rw [hOps]
      exact program_positions (tables r.cut)
    have hOrder := List.pairwise_map.mp hF
    rw [List.pairwise_filterMap]
    apply hOrder.imp
    intro a b h p hp q hq _
    obtain ⟨y,x,id,flag,rfl,rfl⟩ := output_provenance hp
    obtain ⟨z,x',id',flag',rfl,rfl⟩ := output_provenance hq
    exact Or.inr ⟨rfl,WithBot.coe_le_coe.mpr h⟩
  · rw [List.pairwise_map]
    apply (runsByHeight tables).imp_of_mem
    intro r s hr hs h p hp q hq he
    obtain ⟨record,hR,hP⟩ := List.mem_filterMap.mp hp
    obtain ⟨rec',hS,hQ⟩ := List.mem_filterMap.mp hq
    obtain ⟨y,x,id,flag,rfl,rfl⟩ := output_provenance hP
    obtain ⟨z,x',id',flag',rfl,rfl⟩ := output_provenance hQ
    change base r.cut+x = base s.cut+x' at he
    change NoLater (r.cut.1.val, (y : WithBot ℕ)) (s.cut.1.val, (z : WithBot ℕ))
    refine Or.inl (lt_of_le_of_ne h.1 ?_)
    intro hHeight
    have hx : x < side r.cut := hSide r.cut ▸
      write_bounded (run_op_mem tables hr hG (List.mem_reverse.mp hR))
    have hx' : x' < side s.cut := hSide s.cut ▸
      write_bounded (run_op_mem tables hs hG (List.mem_reverse.mp hS))
    exact h.2 (cut_equal_at_level (x := base r.cut+x) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hHeight)

private theorem incoming_order {H : ℕ} (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side) :
    (incoming (run tables (VisibleHierarchy.cutList H)).out).Pairwise
      (fun a b => a.vertex = b.vertex → Earlier (inputKey a) (inputKey b)) := by
  rw [incoming,List.flatMap_def,List.pairwise_flatten]
  constructor
  · intro block hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have hr' := List.mem_reverse.mp hr
    have he := (run_mem tables |>.mp hr').2
    have hOps : r.runtime.records.reverse.map Prod.fst = (program (tables r.cut)).out := by
      rw [he,runCut_trace (tables r.cut) (hG r.cut)]
    have hF : (r.runtime.records.reverse.map Prod.fst).Pairwise QueryOrder := by
      rw [hOps]
      exact program_query_order (tables r.cut)
    have hForward := List.pairwise_map.mp hF
    have hOrder := List.pairwise_reverse.mp hForward
    rw [List.pairwise_filterMap]
    apply hOrder.imp_of_mem
    intro a b ha hb h p hp q hq hVert
    obtain ⟨y,lo,hi,id,rfl,rfl⟩ := input_provenance hp
    obtain ⟨z,lo',hi',id',rfl,rfl⟩ := input_provenance hq
    have hY : y = z := by
      change base r.cut+side r.cut+y = base r.cut+side r.cut+z at hVert
      exact Nat.add_left_cancel hVert
    subst z
    have hUpper : hi ≤ lo' := h y lo' hi' lo hi rfl rfl
    have hQ := run_op_mem tables hr' hG ha
    obtain ⟨last,_,hPartition⟩ := row_query_iff.mp ((program_mem _).mp hQ).2
    obtain ⟨_,_,he, hWidth,_⟩ := partition_nonempty y (last+1) _ hPartition
    cases he
    exact Or.inr ⟨rfl, WithBot.coe_lt_coe.mpr (hWidth.trans_le hUpper)⟩
  · rw [List.pairwise_map,List.pairwise_reverse]
    apply (runsByHeight tables).imp_of_mem
    intro s r hs hr h p hp q hq he
    obtain ⟨record,hR,hP⟩ := List.mem_filterMap.mp hp
    obtain ⟨rec',hS,hQ⟩ := List.mem_filterMap.mp hq
    obtain ⟨y,lo,hi,id,rfl,rfl⟩ := input_provenance hP
    obtain ⟨z,lo',hi',id',rfl,rfl⟩ := input_provenance hQ
    change base r.cut+side r.cut+y = base s.cut+side s.cut+z at he
    change Earlier (H-(r.cut.1.val+1),(lo : WithBot ℕ)) (H-(s.cut.1.val+1),(lo' : WithBot ℕ))
    have hy : y < side r.cut := hSide r.cut ▸
      ((program_mem _).mp (run_op_mem tables hr hG hR)).1
    have hz : z < side s.cut := hSide s.cut ▸
      ((program_mem _).mp (run_op_mem tables hs hG hS)).1
    have hStrict : s.cut.1.val < r.cut.1.val := by
      apply lt_of_le_of_ne h.1
      intro hHeight
      exact h.2 (cut_equal_at_level (x := base r.cut+side r.cut+y)
        ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hHeight)
    have hRH := r.cut.1.isLt
    have hSH := s.cut.1.isLt
    exact Or.inl (by omega)

theorem prepare_out_order {H n : ℕ} (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    {v : ℕ} (hv : v < n) :
    ((prepare n tables).out.2.leftPorts.getD v []).Pairwise (fun a b => NoLater (outputKey a) (outputKey b)) := by
  rw [prepare,outgoing_get _ hv]
  apply ((outgoing_order tables hSide hG).filter _).imp_of_mem
  intro a b ha hb h
  exact h ((of_decide_eq_true (List.mem_filter.mp ha).2).trans
    (of_decide_eq_true (List.mem_filter.mp hb).2).symm)

theorem prepare_in_order {H n : ℕ} (tables : CutIndex H → Arrays)
    (hSide : ∀ i, (tables i).side = side i)
    (hG : ∀ i y x, (tables i).g y = some x → x < (tables i).side)
    {v : ℕ} (hv : v < n) :
    ((prepare n tables).out.2.rightPorts.getD v []).Pairwise (fun a b => Earlier (inputKey a) (inputKey b)) := by
  rw [prepare,incoming_get _ hv]
  apply ((incoming_order tables hSide hG).filter _).imp_of_mem
  intro a b ha hb h
  exact h ((of_decide_eq_true (List.mem_filter.mp ha).2).trans
    (of_decide_eq_true (List.mem_filter.mp hb).2).symm)

end ConvexLean.CutSchedule.SparseCutOrder
