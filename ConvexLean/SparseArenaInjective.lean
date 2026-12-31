import ConvexLean.SparseArenaBounds

/-! Raw numeric identifiers distinguish all actual arena nodes. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OfflineTimeTree SparsePortOffsets

section Concrete

variable {n H : ℕ} {G : OrderedGraph (Fin n)} {F : CutFamily G H} {hPad : n ≤ 2^H}
variable (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
variable (fallback : Fin n) (test : Fin n → Fin n → Bool)

theorem live_inputs_port {v w : ℕ} {p q : AtVertex H}
    (layout : Layout F hPad ((SparseLiveAssembly.prepare F hG fallback test).out).ports ((SparseLiveAssembly.prepare F hG fallback test).out).entry) (hv : v < n) (hw : w < n)
    (hp : p ∈ ((SparseLiveAssembly.prepare F hG fallback test).out).ports.inputs v) (hq : q ∈ ((SparseLiveAssembly.prepare F hG fallback test).out).ports.inputs w) (he : p.port = q.port) :
    v = w ∧ p = q := by
  obtain ⟨hv',i,y,lo,hi,id,hP,rfl⟩ := (prepare_in_mem F.arrays hv).mp
    ((layout.inputs ⟨v,hv⟩).subset hp)
  obtain ⟨hw',j,z,lo',hi',id',hQ,rfl⟩ := (prepare_in_mem F.arrays hw).mp
    ((layout.inputs ⟨w,hw⟩).subset hq)
  have hI : i = j := congrArg Port.cut he
  have hId : id = id' := congrArg Port.id he
  subst j id'
  have hOp := recorded_id_injective (runCut_record_ids (F.arrays i)) hP hQ
  cases hOp
  exact ⟨hv'.symm.trans hw',rfl⟩

theorem live_outputs_port {v w : ℕ} {p q : AtVertex H}
    (layout : Layout F hPad ((SparseLiveAssembly.prepare F hG fallback test).out).ports ((SparseLiveAssembly.prepare F hG fallback test).out).entry) (hv : v < n) (hw : w < n)
    (hp : p ∈ ((SparseLiveAssembly.prepare F hG fallback test).out).ports.outputs v) (hq : q ∈ ((SparseLiveAssembly.prepare F hG fallback test).out).ports.outputs w) (he : p.port = q.port) :
    v = w ∧ p = q := by
  obtain ⟨hv',i,t,x,id,first,hP,rfl⟩ := (prepare_out_mem F.arrays hv).mp
    ((layout.outputs ⟨v,hv⟩).subset hp)
  obtain ⟨hw',j,t',x',id',first',hQ,rfl⟩ := (prepare_out_mem F.arrays hw).mp
    ((layout.outputs ⟨w,hw⟩).subset hq)
  have hI : i = j := congrArg Port.cut he
  have hId : id = id' := congrArg Port.id he
  subst j id'
  have hOp := recorded_id_injective (runCut_record_ids (F.arrays i)) hP hQ
  cases hOp
  exact ⟨hv'.symm.trans hw',rfl⟩

private def band {H : ℕ} (n mass : ℕ) (u : Node H) : ℕ × ℕ :=
  match u with
  | .source => (0,1)
  | .sink => (1,2)
  | .initial _ => (2,2+n)
  | .auxiliary _ => (2+n,2+n+mass)
  | .arrived .. => (2+n+mass,2+n+2*mass)
  | .choice .. => (2+n+2*mass,2+n+3*mass)

private theorem choice_address {v j : ℕ}
    (layout : Layout F hPad ((SparseLiveAssembly.prepare F hG fallback test).out).ports ((SparseLiveAssembly.prepare F hG fallback test).out).entry) (hv : v < n)
    (hj : j < (((SparseLiveAssembly.prepare F hG fallback test).out).ports.outputs v).length) :
    ∃ p i, (((SparseLiveAssembly.prepare F hG fallback test).out).ports.outputs v)[j]? = some p ∧ address ((SparseLiveAssembly.prepare F hG fallback test).out).offsets p.port = some i ∧
      i < ((SparseLiveAssembly.prepare F hG fallback test).out).offsets.total ∧ rawCode n (SparseLiveAssembly.prepare F hG fallback test).out (choiceColumns n ((SparseLiveAssembly.prepare F hG fallback test).out).ports) (.choice v j) =
        2+n+2*((SparseLiveAssembly.prepare F hG fallback test).out).offsets.total+i := by
  let p := (((SparseLiveAssembly.prepare F hG fallback test).out).ports.outputs v)[j]'hj
  have hP : (((SparseLiveAssembly.prepare F hG fallback test).out).ports.outputs v)[j]? = some p := List.getElem?_eq_getElem hj
  obtain ⟨i,ha,hi,_⟩ := output_address hG fallback test layout hv (List.mem_of_getElem? hP)
  refine ⟨p,i,hP,ha,hi,?_⟩
  simp only [rawCode,choiceColumns_lookup _ hv,hP,Option.map_some,Option.bind,ha,Option.getD_some]

private theorem in_band (layout : Layout F hPad ((SparseLiveAssembly.prepare F hG fallback test).out).ports ((SparseLiveAssembly.prepare F hG fallback test).out).entry)
    {a : Node H} (ha : Present n (SparseLiveAssembly.prepare F hG fallback test).out a) :
    (band n ((SparseLiveAssembly.prepare F hG fallback test).out).offsets.total a).1 ≤ rawCode n (SparseLiveAssembly.prepare F hG fallback test).out (choiceColumns n ((SparseLiveAssembly.prepare F hG fallback test).out).ports) a ∧
      rawCode n (SparseLiveAssembly.prepare F hG fallback test).out (choiceColumns n ((SparseLiveAssembly.prepare F hG fallback test).out).ports) a < (band n ((SparseLiveAssembly.prepare F hG fallback test).out).offsets.total a).2 := by
  cases ha with
  | source => simp [band,rawCode]
  | sink => simp [band,rawCode]
  | initial hv => simp only [rawCode,band]; omega
  | arrived hv hp =>
    obtain ⟨i,hi,hI,_⟩ := input_address hG fallback test layout hv hp
    simp only [rawCode,band,hi,Option.getD_some]
    omega
  | @auxiliary r id hr hId =>
    obtain ⟨i,hi,hI,_⟩ := actual_aux_address hG fallback test (.auxiliary hr hId)
    simp only [rawCode,band,hi,Option.getD_some]
    omega
  | choice hv hj =>
    obtain ⟨_,_,_,_,hI,hi⟩ := choice_address hG fallback test layout hv hj
    rw [hi]
    simp only [band]
    omega

private theorem code_address_inj {p q : Port H} {i j : ℕ}
    (hp : address ((SparseLiveAssembly.prepare F hG fallback test).out).offsets p = some i) (hq : address ((SparseLiveAssembly.prepare F hG fallback test).out).offsets q = some j)
    (he : i = j) : p = q :=
  build_address_injective hp (he.symm ▸ hq)

theorem rawCode_inj (layout : Layout F hPad ((SparseLiveAssembly.prepare F hG fallback test).out).ports ((SparseLiveAssembly.prepare F hG fallback test).out).entry)
    {a b : Node H} (ha : Present n (SparseLiveAssembly.prepare F hG fallback test).out a) (hb : Present n (SparseLiveAssembly.prepare F hG fallback test).out b)
    (he : rawCode n (SparseLiveAssembly.prepare F hG fallback test).out (choiceColumns n ((SparseLiveAssembly.prepare F hG fallback test).out).ports) a = rawCode n (SparseLiveAssembly.prepare F hG fallback test).out (choiceColumns n ((SparseLiveAssembly.prepare F hG fallback test).out).ports) b) : a = b := by
  have hl := in_band hG fallback test layout ha
  have hr := in_band hG fallback test layout hb
  cases ha <;> cases hb <;> simp only [band] at hl hr
  all_goals first | rfl | (exfalso; omega) | skip
  case initial.initial =>
    simp only [rawCode] at he
    congr 1
    omega
  case arrived.arrived v p hv hp w q hw hq =>
    obtain ⟨i,hi,_,_⟩ := input_address hG fallback test layout hv hp
    obtain ⟨j,hj,_,_⟩ := input_address hG fallback test layout hw hq
    simp only [rawCode,hi,hj,Option.getD_some] at he
    have hPort := code_address_inj hG fallback test hi hj (by omega)
    exact congrArg₂ Node.arrived (live_inputs_port hG fallback test layout hv hw hp hq hPort).1 hPort
  case choice.choice v j hv hj w k hw hk =>
    obtain ⟨p,i,hP,hA,_,hCode⟩ := choice_address hG fallback test layout hv hj
    obtain ⟨q,l,hQ,hB,_,hCode'⟩ := choice_address hG fallback test layout hw hk
    rw [hCode,hCode'] at he
    have hPort := code_address_inj hG fallback test hA hB (by omega)
    obtain ⟨rfl,rfl⟩ := live_outputs_port hG fallback test layout hv hw (List.mem_of_getElem? hP) (List.mem_of_getElem? hQ) hPort
    have hn := (prepared_out_nodup F.arrays hv).sublist (layout.outputs ⟨v,hv⟩)
    have hjk : j = k := hn.eq_of_getElem?_eq hj (hP.trans hQ.symm)
    exact congrArg (Node.choice v) hjk
  case auxiliary.auxiliary r id hR hId s id' hS hId' =>
    obtain ⟨i,hi,_,_⟩ := actual_aux_address hG fallback test (.auxiliary hR hId)
    obtain ⟨j,hj,_,_⟩ := actual_aux_address hG fallback test (.auxiliary hS hId')
    simp only [rawCode,hi,hj,Option.getD_some] at he
    exact congrArg Node.auxiliary (code_address_inj hG fallback test hi hj (by omega))

end Concrete
end ConvexLean.CutSchedule.SparseCutRuns
