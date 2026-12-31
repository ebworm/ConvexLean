import ConvexLean.VisibilityParentRuns

/-! Scatter an event stream to the sparse changes applied before each boundary source. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ}

abbrev Event (n : ℕ) := Fin n × Change n

def eventRank (e : Event n) : ℕ := e.1.val

def schedule (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n)) : Counted (Plan n) := by
  let work := CutSchedule.bucket n eventRank es
  let visits := List.ofFn fun i : Fin n => Visit.mk (order i) ((work.out.getD i.val []).map Prod.snd)
  have hKeys : visits.map Visit.source = (List.finRange n).map order := by
    simp [visits,List.finRange,List.map_ofFn,Function.comp_def]
  have hNo : (visits.map Visit.source).Nodup := by
    rw [hKeys]
    exact (List.nodup_finRange n).map order.injective
  have hall (p : Fin n) : p ∈ visits.map Visit.source := by
    rw [hKeys]
    exact List.mem_map.mpr ⟨order.symm p,List.mem_finRange _,order.apply_symm_apply p⟩
  exact ⟨⟨first,visits,hNo,hall⟩,work.steps+12*n+8*es.length+16⟩

theorem schedule_steps (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n)) :
    (schedule order first es).steps = 16*n+20*es.length+20 := by
  simp only [schedule,CutSchedule.bucket,CutSchedule.scatter_steps]
  omega

theorem schedule_visit (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n)) (i : Fin n) :
    let vs := (schedule order first es).out.visits
    vs[i.val]'(by simpa [vs,schedule] using i.isLt) =
      ⟨order i,(es.filter fun e => decide (eventRank e=i.val)).map Prod.snd⟩ := by
  simp only [schedule,List.getElem_ofFn,CutSchedule.bucket_get n eventRank es i.isLt]

theorem schedule_totalEdits (order : Fin n ≃ Fin n) (first : List (Change n)) (es : List (Event n)) :
    (schedule order first es).out.totalEdits = first.length+es.length := by
  let work := CutSchedule.bucket n eventRank es
  have hPerm := CutSchedule.arrange_perm n eventRank es (fun e _ => e.1.isLt)
  have hLen := hPerm.length_eq
  rw [CutSchedule.arrange_out,List.length_flatten,List.map_ofFn] at hLen
  have hRows (i : Fin n) : (work.out.getD i.val []).length =
      (es.filter (fun e => decide (eventRank e = i.val))).length := by
    rw [CutSchedule.bucket_get n eventRank es i.isLt]
  have hRowLen : (List.ofFn (fun i : Fin n => (work.out.getD i.val []).length)).sum = es.length := by
    rw [show (fun i : Fin n => (work.out.getD i.val []).length) =
      fun i => (es.filter fun e => decide (eventRank e=i.val)).length from funext hRows]
    exact hLen
  simp only [schedule,Plan.totalEdits,editMass,List.map_ofFn,Function.comp_def,List.length_map]
  exact congrArg (first.length+·) hRowLen

theorem nonredundant_event_count (parent : Fin n → ParentMap n) (next : Fin n → Fin n)
    (order : Fin n ≃ Fin n) (previous : Fin n → Fin n) (es : List (Event n))
    (hNo : (es.map fun e => (previous (order e.1),e.2.child)).Nodup)
    (hChange : ∀ e ∈ es, parent (previous (order e.1)) e.2.child ≠ parent (next (previous (order e.1))) e.2.child) :
    es.length ≤ Fintype.card (ChangeSite next parent) := by
  classical
  let mapped (e : {e : Event n // e ∈ es}) : ChangeSite next parent :=
    ⟨(previous (order e.val.1),e.val.2.child),hChange e.val e.property⟩
  let packed := es.attach.map mapped
  have hEq : packed.map Subtype.val = es.map fun e => (previous (order e.1),e.2.child) := by
    change (es.attach.map mapped).map Subtype.val = _
    rw [List.map_map]
    exact List.attach_map_val (l := es) (f := fun e => (previous (order e.1),e.2.child))
  have hPacked : packed.Nodup := List.Nodup.of_map Subtype.val (hEq.symm ▸ hNo)
  have hSize := packed.toFinset.card_le_univ
  rwa [List.toFinset_card_of_nodup hPacked,List.length_map,List.length_attach] at hSize

theorem schedule_edits_from_intervals {P : Input n} {R : Set Point}
    (hx : Function.Injective (fun v => (P.pt v).1)) (C : BoundaryOrder n)
    (parent : Fin n → ParentMap n) (hNone : ∀ p t, parent p t = none ↔ p=t)
    (hInterval : ∀ (t i j k : Fin n), 0 < i.val → i < j → j < k →
      parent (C.fromRoot t i) t = parent (C.fromRoot t k) t →
        parent (C.fromRoot t i) t = parent (C.fromRoot t j) t)
    (hEdges : ∀ {p v u}, parent p v = some u → v ≠ u ∧ Sees R (P.pt v) (P.pt u))
    (order : Fin n ≃ Fin n) (previous : Fin n → Fin n) (first : List (Change n)) (es : List (Event n))
    (hFirst : first.length ≤ n) (hNo : (es.map fun e => (previous (order e.1),e.2.child)).Nodup)
    (hChange : ∀ e ∈ es, parent (previous (order e.1)) e.2.child ≠ parent (C.next (previous (order e.1))) e.2.child) :
    (schedule order first es).out.totalEdits ≤ 2*(n+(visibleEdges P R).card) := by
  have hEs := nonredundant_event_count parent C.next order previous es hNo hChange
  have hCount := change_count_le_visibility hx C.next parent hEdges (one_departure_of_intervals C parent hNone hInterval)
  rw [schedule_totalEdits]
  omega

end ConvexLean.PolygonVisibility.ParentJournal
