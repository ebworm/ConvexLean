import ConvexLean.SparseCutRuns

/-! Each actual output occurs only once in its chronological port list. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OfflineTimeTree

private theorem output_id {H : ℕ} {i : CutIndex H} {record : Operation × Option ℕ} {p : AtVertex H}
    (h : output i record = some p) : record.2 = some p.port.id ∧ p.port.cut = i := by
  obtain ⟨op,id⟩ := record
  cases op <;> cases id <;> simp_all [output]
  subst p
  exact ⟨rfl,rfl⟩

private theorem output_nodup {H : ℕ} (i : CutIndex H) {records : List (Operation × Option ℕ)}
    (h : (records.filterMap Prod.snd).Nodup) : (records.filterMap (output i)).Nodup := by
  induction records with
  | nil => exact .nil
  | cons r rs ih =>
    have hr : (rs.filterMap Prod.snd).Nodup := by
      cases he : r.2 with
      | none => simpa [List.filterMap_cons,he] using h
      | some id =>
        have hn : (id :: rs.filterMap Prod.snd).Nodup := by simpa only [List.filterMap_cons,he] using h
        exact hn.of_cons
    cases hOut : output i r with
    | none => simpa [List.filterMap_cons,hOut] using ih hr
    | some p =>
      have hs : r.2 = some p.port.id := (output_id hOut).1
      have hn : (p.port.id :: rs.filterMap Prod.snd).Nodup := by
        simpa only [List.filterMap_cons,hs] using h
      rw [List.filterMap_cons,hOut,List.nodup_cons]
      refine ⟨?_,ih hr⟩
      intro hm
      obtain ⟨r',hr',hp⟩ := List.mem_filterMap.mp hm
      exact (List.nodup_cons.mp hn).1 (List.mem_filterMap.mpr ⟨r',hr',(output_id hp).1⟩)

private theorem cuts_distinct {H : ℕ} (tables : CutIndex H → Arrays) {cuts : List (CutIndex H)}
    (h : cuts.Nodup) : (run tables cuts).out.Pairwise (fun a b => a.cut ≠ b.cut) := by
  induction cuts with
  | nil => exact .nil
  | cons i is ih =>
    change (⟨i,(runCut (tables i)).out⟩ :: (run tables is).out).Pairwise (fun a b => a.cut ≠ b.cut)
    refine List.pairwise_cons.mpr ⟨?_,ih h.of_cons⟩
    intro b hb he
    change i = b.cut at he
    exact (List.nodup_cons.mp h).1 (by rw [he]; exact (run_mem tables |>.mp hb).1)

theorem outgoing_nodup {H : ℕ} (tables : CutIndex H → Arrays) {cuts : List (CutIndex H)}
    (h : cuts.Nodup) : (outgoing (run tables cuts).out).Nodup := by
  let collect := fun r : Result H => r.runtime.records.reverse.filterMap (output r.cut)
  change (((run tables cuts).out.map collect).flatten).Pairwise (· ≠ ·)
  rw [List.pairwise_flatten]
  constructor
  · intro row hRow
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hRow
    have hn := runCut_record_ids (tables r.cut)
    have hEq := (run_mem tables |>.mp hr).2
    apply output_nodup
    simpa only [hEq,List.filterMap_reverse,List.nodup_reverse] using hn
  · rw [List.pairwise_map]
    apply (cuts_distinct tables h).imp
    intro r s hRS x hx y hy he
    subst y
    obtain ⟨rp,_,hR⟩ := List.mem_filterMap.mp hx
    obtain ⟨sp,_,hS⟩ := List.mem_filterMap.mp hy
    exact hRS ((output_id hR).2.symm.trans (output_id hS).2)

theorem prepared_out_nodup {H n v : ℕ} (tables : CutIndex H → Arrays) (hv : v < n) :
    ((prepare n tables).out.2.leftPorts.getD v []).Nodup := by
  rw [prepare,outgoing_get _ hv]
  exact (outgoing_nodup tables (VisibleHierarchy.cutList_nodup H)).filter _

end ConvexLean.CutSchedule.SparseCutRuns
