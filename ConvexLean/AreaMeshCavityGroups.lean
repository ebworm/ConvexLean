import ConvexLean.AreaMeshAdjacency

/-! Partition a fine mesh into deleted vertex cavities and unchanged faces. -/
namespace ConvexLean.AreaPointLocation

open Cost (Counted)
open CutSchedule (bucket bucket_get scatter_steps)

structure FaceCorners (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n

def FaceCorners.contains {n : ℕ} (face : FaceCorners n) (v : Fin n) : Prop := v = face.a ∨ v = face.b ∨ v = face.c

def FaceCorners.removedCorner {n : ℕ} (face : FaceCorners n) (remove : Fin n → Bool) : Option (Fin n) :=
  if remove face.a then some face.a else if remove face.b then some face.b else if remove face.c then some face.c else none

theorem FaceCorners.removedCorner_some {n : ℕ} (face : FaceCorners n) (remove : Fin n → Bool) (v : Fin n)
    (h : face.removedCorner remove = some v) : face.contains v ∧ remove v = true := by
  by_cases ha : remove face.a = true
  · rw [removedCorner, ite_eq_left ha, Option.some.injEq] at h
    exact ⟨Or.inl h.symm, h ▸ ha⟩
  by_cases hb : remove face.b = true
  · rw [removedCorner, ite_eq_right ha, ite_eq_left hb, Option.some.injEq] at h
    exact ⟨Or.inr (Or.inl h.symm), h ▸ hb⟩
  by_cases hc : remove face.c = true
  · rw [removedCorner, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc, Option.some.injEq] at h
    exact ⟨Or.inr (Or.inr h.symm), h ▸ hc⟩
  rw [removedCorner, ite_eq_right ha, ite_eq_right hb, ite_eq_right hc] at h
  cases h

theorem FaceCorners.removedCorner_none {n : ℕ} (face : FaceCorners n) (remove : Fin n → Bool) :
    face.removedCorner remove = none ↔ ∀ v, face.contains v → remove v = false := by
  constructor
  · intro h
    have ha : remove face.a = false := by cases ha : remove face.a <;> simp_all [removedCorner]
    have hb : remove face.b = false := by cases hb : remove face.b <;> simp_all [removedCorner]
    have hc : remove face.c = false := by cases hc : remove face.c <;> simp_all [removedCorner]
    rintro v (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc
  · intro h
    simp [removedCorner, h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))]

theorem FaceCorners.removedCorner_unique {n : ℕ} (face : FaceCorners n) (remove : Fin n → Bool)
    (hOne : ∀ u v, face.contains u → face.contains v → remove u = true → remove v = true → u = v)
    (v : Fin n) : face.removedCorner remove = some v ↔ face.contains v ∧ remove v = true := by
  refine ⟨face.removedCorner_some remove v, ?_⟩
  rintro ⟨hV, hv⟩
  cases hCorner : face.removedCorner remove with
  | none =>
    have hFalse := (face.removedCorner_none remove).mp hCorner v hV
    rw [hv] at hFalse
    cases hFalse
  | some u =>
    obtain ⟨hU, hu⟩ := face.removedCorner_some remove u hCorner
    rw [hOne u v hU hV hu hv]

def cavityKey {n : ℕ} (remove : Fin n → Bool) (faces : Array (FaceCorners n)) (i : Fin faces.size) : ℕ :=
  match faces[i.val].removedCorner remove with
  | none => n + i.val
  | some v => v.val

def groupMeshCavities {n : ℕ} (remove : Fin n → Bool) (faces : Array (FaceCorners n)) :
    Counted (Array (List (Fin faces.size))) :=
  let work := bucket (n + faces.size) (cavityKey remove faces) (List.finRange faces.size)
  ⟨work.out, work.steps + 12 * faces.size + 4⟩

theorem groupMeshCavities_steps {n : ℕ} (remove : Fin n → Bool) (faces : Array (FaceCorners n)) :
    (groupMeshCavities remove faces).steps = 28 * faces.size + 4 * n + 8 := by
  simp only [groupMeshCavities, bucket, scatter_steps, List.length_finRange]
  omega

theorem groupMeshCavities_mem {n : ℕ} (remove : Fin n → Bool) (faces : Array (FaceCorners n))
    (i : Fin faces.size) (j : ℕ) (hj : j < n + faces.size) :
    i ∈ (groupMeshCavities remove faces).out.getD j [] ↔ cavityKey remove faces i = j := by
  simp only [groupMeshCavities, bucket_get _ _ _ hj, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

theorem groupMeshCavities_removed {n : ℕ} (remove : Fin n → Bool) (faces : Array (FaceCorners n))
    (hOne : ∀ (i : Fin faces.size) u v, faces[i.val].contains u → faces[i.val].contains v →
      remove u = true → remove v = true → u = v) (v : Fin n) (i : Fin faces.size) :
    i ∈ (groupMeshCavities remove faces).out.getD v.val [] ↔ faces[i.val].contains v ∧ remove v = true := by
  rw [groupMeshCavities_mem _ _ _ _ (v.isLt.trans_le (Nat.le_add_right _ _))]
  rw [← FaceCorners.removedCorner_unique _ _ (hOne i)]
  unfold cavityKey
  cases h : faces[i.val].removedCorner remove with
  | none => simp [show n + i.val ≠ v.val by have ht := v.isLt; omega]
  | some u => simp only [Option.some.injEq, Fin.val_inj]

theorem groupMeshCavities_independent {n : ℕ} (edges : Finset (Fin n × Fin n)) (remove : Fin n → Bool)
    (faces : Array (FaceCorners n))
    (hFaces : ∀ (i : Fin faces.size) u v, faces[i.val].contains u → faces[i.val].contains v → u ≠ v →
      (u, v) ∈ edges ∨ (v, u) ∈ edges)
    (hIndependent : Independent (meshNeighbors edges) (Finset.univ.filter fun v => remove v))
    (v : Fin n) (i : Fin faces.size) :
    i ∈ (groupMeshCavities remove faces).out.getD v.val [] ↔ faces[i.val].contains v ∧ remove v = true := by
  apply groupMeshCavities_removed remove faces _ v i
  intro j a b ha hb hA hB
  by_contra hne
  exact hIndependent a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
    b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩) hne
    ((mem_meshNeighbors edges a b).mpr (hFaces j a b ha hb hne))

theorem groupMeshCavities_unchanged {n : ℕ} (remove : Fin n → Bool) (faces : Array (FaceCorners n))
    (i j : Fin faces.size) :
    i ∈ (groupMeshCavities remove faces).out.getD (n + j.val) [] ↔
      i = j ∧ ∀ v, faces[i.val].contains v → remove v = false := by
  rw [groupMeshCavities_mem _ _ _ _ (Nat.add_lt_add_left j.isLt n), ← FaceCorners.removedCorner_none]
  unfold cavityKey
  cases h : faces[i.val].removedCorner remove with
  | none => simp only [Nat.add_right_inj, Fin.val_inj, true_and, and_true]
  | some v => simp [show v.val ≠ n + j.val by have ht := v.isLt; omega]

end ConvexLean.AreaPointLocation
