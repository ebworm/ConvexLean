import ConvexLean.CutOffset
import ConvexLean.OfflineReplay

/-! Each query sees every write through its position, including tied writes. -/
namespace ConvexLean.CutSchedule

open OfflineTimeTree

def Operation.phase : Operation → ℕ
  | .write _ _ true => 0
  | .write _ _ false => 1
  | .query .. => 2

theorem row_phase (A : Arrays) (y : ℕ) (es : List Event) :
    (row A y es).Pairwise (fun a b => a.phase ≤ b.phase) := by
  unfold row
  rw [List.pairwise_append, List.pairwise_append]
  have hPart {q : Operation} (hq : q ∈ (match A.g y with
      | none => []
      | some last => partition y (last+1) (keysOf .split es))) : q.phase = 2 := by
    cases hg : A.g y with
    | none => simp [hg] at hq
    | some last =>
      rw [hg] at hq
      obtain ⟨lo,hi,rfl,_,_⟩ := partition_nonempty y (last+1) _ hq
      rfl
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact le_rfl
  · apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact le_rfl
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact Nat.zero_le _
  · exact List.pairwise_of_forall_mem_list (fun a ha b hb => by rw [hPart ha,hPart hb])
  · intro a ha b hb
    rw [hPart hb]
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact (by decide : 0 ≤ 2)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact (by decide : 1 ≤ 2)

theorem program_chronology (A : Arrays) : (program A).out.Pairwise
    (fun q r => q.position < r.position ∨ q.position = r.position ∧ q.phase ≤ r.phase) := by
  change (List.ofFn fun y : Fin A.side => row A y.val (eventsAt A y.val)).flatten.Pairwise _
  rw [List.pairwise_flatten]
  constructor
  · intro rs hr
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
    apply (row_phase A y.val (eventsAt A y.val)).imp_of_mem
    intro q r hq hr hp
    exact Or.inr ⟨(row_position _ _ _ hq).trans (row_position _ _ _ hr).symm,hp⟩
  · rw [List.pairwise_ofFn]
    intro i j hij q hq r hr
    exact Or.inl (by simpa only [row_position _ _ _ hq,row_position _ _ _ hr] using
      (show i.val < j.val from hij))

theorem write_before_query_iff {A : Arrays} {k y lo hi pos x : ℕ} {first : Bool}
    (hQ : (program A).out[k]? = some (.query y lo hi)) :
    Operation.write pos x first ∈ (program A).out.take k ↔
      pos ≤ y ∧ Operation.write pos x first ∈ (program A).out := by
  obtain ⟨hK,hQuery⟩ := List.getElem?_eq_some_iff.mp hQ
  constructor
  · intro hW
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hW
    have hjk : j < k := hj.trans_le (List.length_take_le _ _)
    have hj' : j < (program A).out.length := hjk.trans hK
    have hW' : (program A).out[j] = .write pos x first := by
      simpa only [List.getElem_take] using he
    have hOrder := List.pairwise_iff_getElem.mp (program_positions A) _ _ hj' hK hjk
    rw [hW',hQuery] at hOrder
    exact ⟨hOrder, List.mem_iff_getElem.mpr ⟨j,hj',hW'⟩⟩
  · rintro ⟨hY,hW⟩
    obtain ⟨j,hj,hWrite⟩ := List.mem_iff_getElem.mp hW
    have hjk : j < k := by
      rcases lt_trichotomy j k with h | rfl | h
      · exact h
      · rw [hQuery] at hWrite
        contradiction
      · have hOrder := List.pairwise_iff_getElem.mp (program_chronology A) _ _ hK hj h
        rw [hQuery,hWrite] at hOrder
        rcases hOrder with hP | ⟨hPos,hPhase⟩
        · exact (hY.not_gt hP).elim
        · cases first <;> contradiction
    have hJ : j < ((program A).out.take k).length := by rw [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨j,hJ,by simpa only [List.getElem_take] using hWrite⟩

end ConvexLean.CutSchedule
