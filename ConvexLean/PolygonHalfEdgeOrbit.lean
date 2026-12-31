import ConvexLean.PolygonHalfEdgeSuccessor

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)

variable {k : Nat}

def Follows (next : Fin k → Fin k) : Fin k → List (Fin k) → Fin k → Prop
  | start,[],stop => stop = start
  | start,a :: rest,stop => a = start ∧ Follows next (next a) rest stop

theorem Follows.last_to_stop {next : Fin k → Fin k} {start stop : Fin k} {trail : List (Fin k)}
    (h : Follows next start trail stop) (hNonempty : trail ≠ []) : ∃ d ∈ trail, next d = stop := by
  induction trail generalizing start with
  | nil => exact (hNonempty rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨a,List.mem_cons_self,h.2.symm⟩
    | cons b tail =>
      obtain ⟨d,hd,he⟩ := ih h.2 (by simp)
      exact ⟨d,List.mem_cons_of_mem _ hd,he⟩

theorem Follows.successor_mem_or_stop {next : Fin k → Fin k} {start stop d : Fin k} {trail : List (Fin k)}
    (h : Follows next start trail stop) (hd : d ∈ trail) : next d ∈ trail ∨ next d = stop := by
  induction trail generalizing start with
  | nil => cases hd
  | cons a rest ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · cases rest with
      | nil => exact Or.inr h.2.symm
      | cons b rest => exact Or.inl (h.2.1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    · exact (ih h.2 hd).imp (List.mem_cons_of_mem a) id

theorem Follows.start_or_predecessor {next : Fin k → Fin k} {start stop d : Fin k} {trail : List (Fin k)}
    (h : Follows next start trail stop) (hd : d ∈ trail) : d = start ∨ ∃ a ∈ trail, next a = d := by
  induction trail generalizing start with
  | nil => cases hd
  | cons a rest ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Or.inl h.1
    · rcases ih h.2 hd with he | ⟨b,hb,he⟩
      · exact Or.inr ⟨a,List.mem_cons_self,he.symm⟩
      · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,he⟩

theorem Follows.stop_eq_start_if_seen {next : Fin k → Fin k} (hi : Function.Injective next)
    {start stop : Fin k} {trail : List (Fin k)} (h : Follows next start trail stop) (hNo : trail.Nodup)
    (hSeen : stop ∈ trail) : stop = start := by
  induction trail generalizing start with
  | nil => cases hSeen
  | cons a rest ih =>
    obtain ⟨hFresh,hTail⟩ := List.nodup_cons.mp hNo
    rcases List.mem_cons.mp hSeen with he | he
    · exact he.trans h.1
    · have hStop := ih h.2 hTail he
      obtain ⟨last,hLast,hNext⟩ := h.2.last_to_stop (fun hNil => List.not_mem_nil (hNil ▸ he))
      exact (hFresh ((hi (hNext.trans hStop)) ▸ hLast)).elim

theorem Follows.read_through {next : Fin k → Fin k} {start stop : Fin k} {trail : List (Fin k)}
    (h : Follows next start trail stop) {p : Fin k → Prop} (hClosed : ∀ i, p (next i) ↔ p i) :
    p stop ↔ p start := by
  induction trail generalizing start with
  | nil => rw [h]
  | cons a rest ih => exact (ih h.2).trans ((hClosed a).trans (h.1 ▸ Iff.rfl))

structure OrbitRead (k : Nat) where
  trail : List (Fin k)
  visited : Vector Bool k
  stop : Fin k

def walkUnmarked (next : Fin k → Fin k) : Nat → Fin k → Vector Bool k → Counted (OrbitRead k)
  | 0, start, seen => ⟨⟨[],seen,start⟩,4⟩
  | fuel+1, start, seen =>
    if seen.get start then ⟨⟨[],seen,start⟩,8⟩
    else
      let walked := walkUnmarked next fuel (next start) (seen.set start true)
      ⟨⟨start :: walked.out.trail,walked.out.visited,walked.out.stop⟩,walked.steps+12⟩

private theorem mark_visit (seen : Vector Bool k) (a d : Fin k) :
    (seen.set a true).get d = true ↔ d = a ∨ seen.get d = true := by
  change (seen.set a true)[d.val] = true ↔ _
  by_cases h : d = a
  · subst d; simp
  · rw [Vector.getElem_set_ne a.isLt d.isLt (fun he => h (Fin.ext he.symm))]
    simp [h,show seen[d.val] = seen.get d from rfl]

structure OrbitInvariant (next : Fin k → Fin k) (fuel : Nat) (start : Fin k) (seen : Vector Bool k)
    (out : Counted (OrbitRead k)) : Prop where
  trace : Follows next start out.out.trail out.out.stop
  nodup : out.out.trail.Nodup
  fresh : ∀ d ∈ out.out.trail, seen.get d = false
  marks : ∀ d, out.out.visited.get d = true ↔ seen.get d = true ∨ d ∈ out.out.trail
  done : out.out.visited.get out.out.stop = true ∨ out.out.trail.length = fuel
  steps : out.steps ≤ 12*out.out.trail.length+8

theorem walkUnmarked_verified (next : Fin k → Fin k) (fuel : Nat) (start : Fin k) (seen : Vector Bool k) :
    OrbitInvariant next fuel start seen (walkUnmarked next fuel start seen) := by
  induction fuel generalizing start seen with
  | zero =>
    refine ⟨rfl,.nil,?_,?_,Or.inr rfl,?_⟩
    · intro _ hd
      exact (List.not_mem_nil hd).elim
    · intro d
      change seen.get d = true ↔ seen.get d = true ∨ d ∈ []
      simp
    · change 4 ≤ 8
      decide
  | succ fuel ih =>
    cases hSeen : seen.get start
    · let rest := walkUnmarked next fuel (next start) (seen.set start true)
      have h := ih (next start) (seen.set start true)
      simp only [walkUnmarked,hSeen,ite_false,Bool.false_eq_true]
      refine ⟨⟨rfl,h.trace⟩,List.nodup_cons.mpr ⟨?_,h.nodup⟩,?_,?_,?_,?_⟩
      · intro hMem
        have hv := (mark_visit seen start start).mpr (Or.inl rfl)
        exact Bool.noConfusion ((h.fresh start hMem).symm.trans hv)
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hSeen
        · cases hv : seen.get d
          · rfl
          · exact Bool.noConfusion ((h.fresh d hd).symm.trans ((mark_visit seen start d).mpr (Or.inr hv)))
      · intro d
        rw [h.marks d,mark_visit,List.mem_cons]
        tauto
      · exact h.done.imp id (fun he => congrArg Nat.succ he)
      · have hs := h.steps
        change rest.steps ≤ 12*rest.out.trail.length+8 at hs
        change rest.steps+12 ≤ 12*(rest.out.trail.length+1)+8
        omega
    · simp only [walkUnmarked,hSeen,ite_true]
      refine ⟨rfl,.nil,by simp,by simp,Or.inl hSeen,?_⟩
      change 8 ≤ 8
      decide

def MarksClosed (next : Fin k → Fin k) (seen : Vector Bool k) : Prop :=
  ∀ d, seen.get (next d) = true ↔ seen.get d = true

theorem walkUnmarked_completes_cycle (next : Fin k → Fin k) (hi : Function.Injective next)
    (start : Fin k) (seen : Vector Bool k) (hClosed : MarksClosed next seen) (hFresh : seen.get start = false) :
    let run := walkUnmarked next k start seen
    run.out.trail ≠ [] ∧ Follows next start run.out.trail start ∧ MarksClosed next run.out.visited := by
  intro run
  have h := walkUnmarked_verified next k start seen
  have hK : 0 < k := Nat.zero_lt_of_lt start.isLt
  have hNonempty : run.out.trail ≠ [] := by
    have hShape := Nat.succ_pred_eq_of_pos hK
    have he := congrArg (fun fuel : Nat => walkUnmarked next fuel start seen) hShape.symm
    unfold run
    rw [he,walkUnmarked,hFresh]
    simp
  have hStopMark : run.out.visited.get run.out.stop = true := by
    rcases h.done with hh | hLen
    · exact hh
    · have hAll : run.out.trail.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup h.nodup,Fintype.card_fin]
        exact hLen
      have hMem : run.out.stop ∈ run.out.trail := List.mem_toFinset.mp (hAll.symm ▸ Finset.mem_univ _)
      exact (h.marks _).mpr (Or.inr hMem)
  have hOld : seen.get run.out.stop ≠ true := by
    intro he
    have hg := (h.trace.read_through (p := fun d => seen.get d = true) hClosed).mp he
    exact Bool.noConfusion (hFresh.symm.trans hg)
  have hStopSeen := ((h.marks _).mp hStopMark).resolve_left hOld
  have hStop := h.trace.stop_eq_start_if_seen hi h.nodup hStopSeen
  have hCycle : Follows next start run.out.trail start := by
    have hTrace : Follows next start run.out.trail run.out.stop := h.trace
    rw [show run.out.stop = start from hStop] at hTrace
    exact hTrace
  refine ⟨hNonempty,hCycle,fun d => ?_⟩
  have hFront : start ∈ run.out.trail := by
    cases hCases : run.out.trail with
    | nil => exact (hNonempty hCases).elim
    | cons a rest =>
      rw [hCases] at hCycle
      rw [← hCycle.1]
      exact List.mem_cons_self
  rw [h.marks,h.marks,hClosed]
  apply or_congr_right'
  intro _
  constructor
  · intro hd
    rcases hCycle.start_or_predecessor hd with hStart | ⟨a,ha,he⟩
    · obtain ⟨a,ha,he⟩ := hCycle.last_to_stop hNonempty
      exact hi (he.trans hStart.symm) ▸ ha
    · exact hi he ▸ ha
  · intro hd
    exact (hCycle.successor_mem_or_stop hd).elim id (fun he => he.symm ▸ hFront)

end ConvexLean.PolygonVisibility.HalfEdge
