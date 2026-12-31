import ConvexLean.PolygonHalfEdgeOrder

namespace ConvexLean.PolygonVisibility.HalfEdge

open Cost (Counted)

noncomputable section

variable {n m : Nat}

private abbrev RotationTable (m : Nat) := Vector (Option (Dart m)) (2*m)

private def storeClockwise : List (Dart m × Dart m) → RotationTable m → Counted (RotationTable m)
  | [], table => ⟨table,4⟩
  | (a,b) :: pairs, table =>
    let next := storeClockwise pairs (table.set a (some b))
    ⟨next.out,next.steps+12⟩

private theorem storeClockwise_steps (pairs : List (Dart m × Dart m)) (table : RotationTable m) :
    (storeClockwise pairs table).steps = 12*pairs.length+4 := by
  induction pairs generalizing table with
  | nil => rfl
  | cons e pairs ih => rcases e with ⟨a,b⟩; simp [storeClockwise,ih,Nat.mul_succ]

private theorem storeClockwise_other (pairs : List (Dart m × Dart m)) (table : RotationTable m) {d : Dart m}
    (h : d ∉ pairs.map Prod.fst) : (storeClockwise pairs table).out.get d = table.get d := by
  induction pairs generalizing table with
  | nil => rfl
  | cons e pairs ih =>
    rcases e with ⟨a,b⟩
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [storeClockwise,ih _ h.2]
    change (table.set a (some b))[d.val] = table[d.val]
    exact Vector.getElem_set_ne a.isLt d.isLt (fun he => h.1 (Fin.ext he.symm))

private theorem storeClockwise_read {pairs : List (Dart m × Dart m)} (table : RotationTable m)
    (hNo : (pairs.map Prod.fst).Nodup) {a b : Dart m} (he : (a,b) ∈ pairs) :
    (storeClockwise pairs table).out.get a = some b := by
  induction pairs generalizing table with
  | nil => exact (List.not_mem_nil he).elim
  | cons e pairs ih =>
    rcases e with ⟨u,w⟩
    obtain ⟨hAbsent,hTail⟩ := List.nodup_cons.mp hNo
    rcases List.mem_cons.mp he with h | h
    · cases h
      rw [storeClockwise,storeClockwise_other _ _ hAbsent]
      change (table.set a (some b))[a.val] = some b
      simp
    · exact ih _ hTail h

def clockwiseTable (P : Input n) (edges : Edges n m) : Counted (RotationTable m) :=
  let rows := polarRows P edges
  let pairs := allClockwisePairs rows.out
  let stored := storeClockwise pairs.out (Vector.replicate (2*m) none)
  ⟨stored.out,rows.steps+pairs.steps+stored.steps+8*(2*m)+8⟩

private theorem clockwisePairs_perm (P : Input n) (edges : Edges n m) :
    let pairs := (allClockwisePairs (polarRows P edges).out).out
    (pairs.map Prod.fst).Perm (List.finRange (2*m)) ∧ (pairs.map Prod.snd).Perm (List.finRange (2*m)) := by
  intro pairs
  obtain ⟨hF,hS⟩ := allClockwisePairs_maps (polarRows P edges).out
  have hFlat := polarRows_perm P edges
  exact ⟨hF.trans hFlat,hS.symm ▸ hFlat⟩

theorem clockwiseTable_read (P : Input n) (edges : Edges n m) {a b : Dart m}
    (he : (a,b) ∈ (allClockwisePairs (polarRows P edges).out).out) :
    (clockwiseTable P edges).out.get a = some b :=
  storeClockwise_read _ ((clockwisePairs_perm P edges).1.nodup_iff.mpr (List.nodup_finRange _)) he

theorem clockwiseTable_steps (P : Input n) (edges : Edges n m) :
    (clockwiseTable P edges).steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+120*m+24*n+28 := by
  let rows := polarRows P edges
  let pairs := allClockwisePairs rows.out
  have hRows : rows.out.length = n := by simp [rows,polarRows]
  have hFlat : rows.out.flatten.length = 2*m := by simpa [rows] using (polarRows_perm P edges).length_eq
  have hPairs : pairs.out.length = 2*m := by simpa [pairs,rows] using (clockwisePairs_perm P edges).1.length_eq
  have hR := polarRows_steps P edges
  change rows.steps ≤ _ at hR
  have hPair := allClockwisePairs_steps rows.out
  change pairs.steps = _ at hPair
  rw [hFlat,hRows] at hPair
  change rows.steps+pairs.steps+(storeClockwise pairs.out (Vector.replicate (2*m) none)).steps+8*(2*m)+8 ≤ _
  rw [storeClockwise_steps,hPairs]
  omega

/-- To keep the current face on the left, reverse the incoming dart and
    take the preceding outgoing dart at its destination. -/
def faceNext (P : Input n) (edges : Edges n m) : Counted (Vector (Dart m) (2*m)) :=
  let clockwise := clockwiseTable P edges
  ⟨Vector.ofFn (fun d => (clockwise.out.get (reverse d)).getD d),clockwise.steps+8*(2*m)+4⟩

theorem faceNext_read (P : Input n) (edges : Edges n m) {d after : Dart m}
    (h : (reverse d,after) ∈ (allClockwisePairs (polarRows P edges).out).out) :
    (faceNext P edges).out.get d = after := by
  change (Vector.ofFn (fun i => ((clockwiseTable P edges).out.get (reverse i)).getD i))[d.val] = _
  rw [Vector.getElem_ofFn]
  change ((clockwiseTable P edges).out.get (reverse d)).getD d = _
  rw [clockwiseTable_read P edges h]
  rfl

theorem faceNext_pair (P : Input n) (edges : Edges n m) (d : Dart m) :
    (reverse d,(faceNext P edges).out.get d) ∈ (allClockwisePairs (polarRows P edges).out).out := by
  have h := (clockwisePairs_perm P edges).1.mem_iff.mpr (List.mem_finRange (reverse d))
  obtain ⟨⟨a,b⟩,he,ha⟩ := List.mem_map.mp h
  change a = reverse d at ha
  subst a
  rwa [faceNext_read P edges he]

theorem faceNext_bijective (P : Input n) (edges : Edges n m) : Function.Bijective (faceNext P edges).out.get := by
  have hNo := (clockwisePairs_perm P edges).2.nodup_iff.mpr (List.nodup_finRange _)
  have hi : Function.Injective (faceNext P edges).out.get := by
    intro d e he
    have hPair := List.inj_on_of_nodup_map hNo (faceNext_pair P edges d) (faceNext_pair P edges e) he
    have hReverse := congrArg (reverse ∘ Prod.fst) hPair
    simpa only [Function.comp_apply,reverse_reverse] using hReverse
  exact ⟨hi,Finite.surjective_of_injective hi⟩

theorem faceNext_local_rotation (P : Input n) (edges : Edges n m) (d : Dart m) :
    let u := destination edges d
    let row := (polarRows P edges).out[u.val]'(by simp [polarRows])
    (reverse d,(faceNext P edges).out.get d) ∈ clockwisePairs row ∧
      source edges ((faceNext P edges).out.get d) = u := by
  let result := (faceNext P edges).out.get d
  have h := faceNext_pair P edges d
  rw [allClockwisePairs_list,List.mem_flatMap] at h
  obtain ⟨row,hRow,hPair⟩ := h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hRow
  subst row
  have hi' : i < n := by simpa [polarRows] using hi
  let u : Fin n := ⟨i,hi'⟩
  change (reverse d,result) ∈ clockwisePairs ((polarRows P edges).out[u.val]'hi) at hPair
  let row := (polarRows P edges).out[u.val]'hi
  have hA : reverse d ∈ row := (clockwisePairs_maps row).1.mem_iff.mp (List.mem_map_of_mem hPair)
  have hB : result ∈ row := by rw [← (clockwisePairs_maps row).2]; exact List.mem_map_of_mem hPair
  have ha := (polarRows_members P edges u (reverse d)).mp hA
  have hb := (polarRows_members P edges u result).mp hB
  rw [source_reverse] at ha
  exact ⟨ha.symm ▸ hPair,hb.trans ha.symm⟩

theorem faceNext_steps (P : Input n) (edges : Edges n m) :
    (faceNext P edges).steps ≤ 128*((2*m).log2+2)*max 1 (2*m)+136*m+24*n+32 := by
  have h := clockwiseTable_steps P edges
  change (clockwiseTable P edges).steps+8*(2*m)+4 ≤ _
  omega

end
end ConvexLean.PolygonVisibility.HalfEdge
