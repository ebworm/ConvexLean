import ConvexLean.PolygonHalfEdgeOrbit

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)

noncomputable section

variable {k : Nat}

structure OrbitPartition (k : Nat) where
  cycles : List (List (Fin k))
  marked : Vector Bool k

def collectOrbits (next : Fin k → Fin k) : List (Fin k) → Vector Bool k → Counted (OrbitPartition k)
  | [], seen => ⟨⟨[],seen⟩,4⟩
  | s :: seeds, seen =>
    if seen.get s then
      let later := collectOrbits next seeds seen
      ⟨later.out,later.steps+8⟩
    else
      let current := walkUnmarked next k s seen
      let later := collectOrbits next seeds current.out.visited
      ⟨⟨current.out.trail :: later.out.cycles,later.out.marked⟩,current.steps+later.steps+12⟩

structure OrbitPartitionInvariant (next : Fin k → Fin k) (seeds : List (Fin k)) (seen : Vector Bool k)
    (out : Counted (OrbitPartition k)) : Prop where
  closed : MarksClosed next out.out.marked
  each : ∀ trail ∈ out.out.cycles, trail ≠ [] ∧ ∃ s, Follows next s trail s
  nodup : out.out.cycles.flatten.Nodup
  fresh : ∀ d ∈ out.out.cycles.flatten, seen.get d = false
  marks : ∀ d, out.out.marked.get d = true ↔ seen.get d = true ∨ d ∈ out.out.cycles.flatten
  seeded : ∀ s ∈ seeds, out.out.marked.get s = true
  steps : out.steps ≤ 12*out.out.cycles.flatten.length+20*seeds.length+4

theorem collectOrbits_verified (next : Fin k → Fin k) (hi : Function.Injective next)
    (seeds : List (Fin k)) (seen : Vector Bool k) (hSeen : MarksClosed next seen) :
    OrbitPartitionInvariant next seeds seen (collectOrbits next seeds seen) := by
  induction seeds generalizing seen with
  | nil =>
    refine ⟨hSeen,?_,.nil,?_,?_,?_,?_⟩
    · intro _ hd
      exact (List.not_mem_nil hd).elim
    · intro _ hd
      exact (List.not_mem_nil hd).elim
    · intro d
      change seen.get d = true ↔ seen.get d = true ∨ d ∈ []
      simp
    · intro _ hd
      exact (List.not_mem_nil hd).elim
    · change 4 ≤ 4
      decide
  | cons s ss ih =>
    cases hOld : seen.get s
    · let current := walkUnmarked next k s seen
      let later := collectOrbits next ss current.out.visited
      obtain ⟨hNonempty,hCycle,hClosed⟩ := walkUnmarked_completes_cycle next hi s seen hSeen hOld
      have hWalk := walkUnmarked_verified next k s seen
      have hLater := ih current.out.visited hClosed
      simp only [collectOrbits,hOld,Bool.false_eq_true,ite_false]
      refine ⟨hLater.closed,?_,?_,?_,?_,?_,?_⟩
      · intro trail ht
        rcases List.mem_cons.mp ht with he | ht
        · subst trail
          exact ⟨hNonempty,s,hCycle⟩
        · exact hLater.each _ ht
      · apply List.nodup_append.mpr
        refine ⟨hWalk.nodup,hLater.nodup,?_⟩
        intro a ha b hb he
        subst b
        exact Bool.noConfusion ((hLater.fresh a hb).symm.trans ((hWalk.marks a).mpr (Or.inr ha)))
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · exact hWalk.fresh d hd
        · cases hMark : seen.get d
          · rfl
          · exact Bool.noConfusion ((hLater.fresh d hd).symm.trans ((hWalk.marks d).mpr (Or.inl hMark)))
      · intro d
        change later.out.marked.get d = true ↔ seen.get d = true ∨ d ∈ current.out.trail ++ later.out.cycles.flatten
        rw [hLater.marks,hWalk.marks,List.mem_append]
        tauto
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · have hStart : d ∈ current.out.trail := by
            cases hTrail : current.out.trail with
            | nil => exact (hNonempty hTrail).elim
            | cons a rest =>
              have hPath : Follows next d (a :: rest) d := hTrail ▸ hCycle
              rw [← hPath.1]
              exact List.mem_cons_self
          exact (hLater.marks d).mpr (Or.inl ((hWalk.marks d).mpr (Or.inr hStart)))
        · exact hLater.seeded d hd
      · have hC := hWalk.steps
        have hL := hLater.steps
        change current.steps ≤ 12*current.out.trail.length+8 at hC
        change later.steps ≤ 12*later.out.cycles.flatten.length+20*ss.length+4 at hL
        change current.steps+later.steps+12 ≤ 12*(current.out.trail ++ later.out.cycles.flatten).length+20*(ss.length+1)+4
        rw [List.length_append]
        omega
    · let later := collectOrbits next ss seen
      have hLater := ih seen hSeen
      simp only [collectOrbits,hOld,ite_true]
      refine ⟨hLater.closed,hLater.each,hLater.nodup,hLater.fresh,hLater.marks,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact (hLater.marks d).mpr (Or.inl hOld)
        · exact hLater.seeded d hd
      · have hL := hLater.steps
        change later.steps ≤ 12*later.out.cycles.flatten.length+20*ss.length+4 at hL
        change later.steps+8 ≤ 12*later.out.cycles.flatten.length+20*(ss.length+1)+4
        omega

def extractOrbits (next : Fin k → Fin k) : Counted (List (List (Fin k))) :=
  let result := collectOrbits next (List.finRange k) (Vector.replicate k false)
  ⟨result.out.cycles,result.steps+8*k+8⟩

theorem extractOrbits_verified (next : Fin k → Fin k) (hi : Function.Injective next) :
    let result := extractOrbits next
    result.out.flatten.Perm (List.finRange k) ∧
      (∀ cycle ∈ result.out, cycle ≠ [] ∧ ∃ s, Follows next s cycle s) ∧ result.steps ≤ 40*k+12 := by
  intro result
  let seen := Vector.replicate k false
  let collected := collectOrbits next (List.finRange k) seen
  have hNone (d : Fin k) : seen.get d = false := by
    change seen[d.val] = false
    simp [seen]
  have hClosed : MarksClosed next seen := fun d => by rw [hNone (next d),hNone d]
  have h := collectOrbits_verified next hi (List.finRange k) seen hClosed
  have hPerm : collected.out.cycles.flatten.Perm (List.finRange k) := by
    apply (List.perm_ext_iff_of_nodup h.nodup (List.nodup_finRange k)).mpr
    intro d
    have hMem := List.mem_finRange d
    constructor
    · exact fun _ => hMem
    · intro _
      have hh := (h.marks d).mp (h.seeded d hMem)
      exact hh.resolve_left (fun he => Bool.noConfusion ((hNone d).symm.trans he))
  refine ⟨hPerm,h.each,?_⟩
  have hLen : collected.out.cycles.flatten.length = k := by simpa using hPerm.length_eq
  have hSteps := h.steps
  change collected.steps ≤ 12*collected.out.cycles.flatten.length+20*(List.finRange k).length+4 at hSteps
  rw [hLen,List.length_finRange] at hSteps
  change collected.steps+8*k+8 ≤ _
  omega

def extractFaceCycles {n m : Nat} (P : Input n) (edges : Edges n m) : Counted (List (List (Dart m))) :=
  let next := faceNext P edges
  let cycles := extractOrbits next.out.get
  ⟨cycles.out,next.steps+cycles.steps+4⟩

theorem extractFaceCycles_verified {n m : Nat} (P : Input n) (edges : Edges n m) :
    let result := extractFaceCycles P edges
    result.out.flatten.Perm (List.finRange (2*m)) ∧
      (∀ cycle ∈ result.out, cycle ≠ [] ∧ ∃ s, Follows (faceNext P edges).out.get s cycle s) ∧
      result.steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+216*m+24*n+48 := by
  intro result
  let next := faceNext P edges
  obtain ⟨hPerm,hEach,hTime⟩ := extractOrbits_verified next.out.get (faceNext_bijective P edges).1
  refine ⟨hPerm,hEach,?_⟩
  have hNext := faceNext_steps P edges
  change next.steps ≤ _ at hNext
  change (extractOrbits next.out.get).steps ≤ 40*(2*m)+12 at hTime
  change next.steps+(extractOrbits next.out.get).steps+4 ≤ _
  omega

end
end ConvexLean.PolygonVisibility.HalfEdge
