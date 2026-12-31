import ConvexLean.AreaRecursiveUpperHull
import ConvexLean.AreaUpperCapRanks
import ConvexLean.AreaClosedBoundaryRebase

/-! Prepare two consecutive compact child hulls for their common merge. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope
open Cost (Counted)

noncomputable section

private theorem liftedSites_append (left right : List Write) :
    liftedSites (left ++ right) = liftedSites left ∪ liftedSites right := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (List.mem_append.mp hw).imp (fun h => ⟨w, h, rfl⟩) (fun h => ⟨w, h, rfl⟩)
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact ⟨w, List.mem_append_left _ hw, rfl⟩
    · exact ⟨w, List.mem_append_right _ hw, rfl⟩

theorem UpperEnvelopeCovered.union {L R L' R' : Set Lift} (left : UpperEnvelopeCovered L L')
    (right : UpperEnvelopeCovered R R') : UpperEnvelopeCovered (L ∪ R) (L' ∪ R') := by
  intro q
  obtain ⟨a, ha, hA⟩ := left q
  obtain ⟨b, hb, hB⟩ := right q
  rcases le_total (value q a) (value q b) with h | h
  · exact ⟨b, Or.inr hb, fun w hw => hw.elim (fun hW => (hA w hW).trans h) (hB w)⟩
  · exact ⟨a, Or.inl ha, fun w hw => hw.elim (hA w) (fun hW => (hB w hW).trans h)⟩

theorem CertifiedOrderedDirectory.concat_envelope {cap : ℕ} {left right : List Write}
    (first : CertifiedOrderedDirectory cap left) (second : CertifiedOrderedDirectory cap right)
    (hl : left ≠ []) (hr : right ≠ []) :
    UpperEnvelopeCovered (liftedSites (left ++ right)) (liftedSites (first.retained ++ second.retained)) := by
  rw [liftedSites_append, liftedSites_append]
  exact UpperEnvelopeCovered.union (first.envelope hl) (second.envelope hr)

def joinedChildLift (left right : List Write) : Fin (left.length + right.length) → Lift :=
  let writes := indexedWrites (left ++ right)
  fun i => (writes.get (Fin.cast (List.length_append (as := left) (bs := right)).symm i)).lift

@[simp] theorem joinedChildLift_left (left right : List Write) (i : Fin left.length) :
    joinedChildLift left right (leftBoundaryIndex left.length right.length i) = ((indexedWrites left).get i).lift := by
  simp only [joinedChildLift, indexedWrites_get]
  change (left ++ right)[i.val].lift = left[i.val].lift
  rw [List.getElem_append_left i.isLt]

@[simp] theorem joinedChildLift_right (left right : List Write) (i : Fin right.length) :
    joinedChildLift left right (rightBoundaryIndex left.length right.length i) = ((indexedWrites right).get i).lift := by
  simp only [joinedChildLift, indexedWrites_get]
  change (left ++ right)[left.length + i.val].lift = right[i.val].lift
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

theorem joinedChildLift_strict {left right : List Write} (ordered : OrderedSiteList (left ++ right)) :
    StrictMono fun i : Fin (left.length + right.length) => (joinedChildLift left right i).1.1 := by
  intro i j hij
  have hi : i.val < (left ++ right).length := by simpa only [List.length_append] using i.isLt
  have hj : j.val < (left ++ right).length := by simpa only [List.length_append] using j.isLt
  have h := List.pairwise_iff_getElem.mp ordered.sorted i.val j.val hi hj hij
  simpa only [joinedChildLift, indexedWrites_get, Fin.val_cast] using h

theorem concatOrderedDirectories_closed {cap : ℕ} {left right : List Write}
    (first : CertifiedOrderedDirectory cap left) (second : CertifiedOrderedDirectory cap right) :
    let m := first.retained.length
    let n := second.retained.length
    let rows := (concatBoundaryRows first.rows second.rows).out
    let lift := joinedChildLift first.retained second.retained
    ClosedUpperBoundaryDirectory lift (Finset.univ.map (leftBoundaryIndex m n)) rows ∧
      ClosedUpperBoundaryDirectory lift (Finset.univ.map (rightBoundaryIndex m n)) rows := by
  let lift := joinedChildLift first.retained second.retained
  have hL : lift ∘ leftBoundaryIndex first.retained.length second.retained.length = fun i => ((indexedWrites first.retained).get i).lift := by
    funext i
    apply joinedChildLift_left
  have hR : lift ∘ rightBoundaryIndex first.retained.length second.retained.length = fun i => ((indexedWrites second.retained).get i).lift := by
    funext i
    apply joinedChildLift_right
  exact concatBoundaryRows_closed lift first.rows second.rows first.size second.size
    (hL.symm ▸ first.closed) (hR.symm ▸ second.closed)

theorem boundaryRowsPieces_eq_indexedWork {n : ℕ} (rows : Array (BoundaryCursorData (Fin n)))
    (size : rows.size = n) : boundaryRowsPieces rows = indexedBoundaryWork n rows := by
  let row (i : Fin n) := rows.getD i.val (emptyBoundaryCursor _)
  have listRows : rows.toList = (List.finRange n).map row := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi hj
      have hIn : i < rows.size := by simpa only [Array.length_toList] using hi
      simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList]
      change rows[i] = rows.getD i (emptyBoundaryCursor _)
      simp [Array.getD, hIn]
  have hAll : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [boundaryRowsPieces, listRows, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange n), hAll]
  rfl

theorem concatOrderedDirectories_steps {cap : ℕ} {left right : List Write}
    (first : CertifiedOrderedDirectory cap left) (second : CertifiedOrderedDirectory cap right) :
    (concatBoundaryRows first.rows second.rows).steps ≤
      (32 + 16 * cap) * (left.length + right.length) + 8 := by
  have hLength := Nat.add_le_add first.retained_sublist.length_le second.retained_sublist.length_le
  have hMass := Nat.add_le_add first.mass second.mass
  rw [← Nat.mul_add] at hMass
  rw [(concatBoundaryRows_verified first.rows second.rows first.size second.size).2.2.2.2,
    boundaryRowsPieces_eq_indexedWork first.rows first.size, boundaryRowsPieces_eq_indexedWork second.rows second.size]
  calc
    _ ≤ 32 * (first.retained.length + second.retained.length) +
        16 * (cap * (first.retained.length + second.retained.length)) + 8 := by
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hMass) _) _
    _ = (32 + 16 * cap) * (first.retained.length + second.retained.length) + 8 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hLength) _

end
end ConvexLean.AreaBuckets
