import ConvexLean.PolygonHalfEdgeIdentification

namespace ConvexLean.PolygonVisibility.HalfEdge

variable {k n m : Nat}

def CyclicRotation {α : Type} (xs ys : List α) : Prop :=
  ∃ lead suffix, ys = lead ++ suffix ∧ xs = suffix ++ lead

theorem CyclicRotation.mem_iff {α : Type} {xs ys : List α} (h : CyclicRotation xs ys) (a : α) :
    a ∈ xs ↔ a ∈ ys := by
  obtain ⟨lead,suffix,hY,hX⟩ := h
  rw [hY,hX,List.mem_append,List.mem_append,or_comm]

private theorem follows_append {next : Fin k → Fin k} {start mid stop : Fin k} {xs ys : List (Fin k)}
    (hX : Follows next start xs mid) (hY : Follows next mid ys stop) : Follows next start (xs++ys) stop := by
  induction xs generalizing start with
  | nil =>
    have he : mid = start := hX
    exact he ▸ hY
  | cons a xs ih => exact ⟨hX.1,ih hX.2⟩

private theorem follows_split {next : Fin k → Fin k} {start stop : Fin k} {xs ys : List (Fin k)}
    (h : Follows next start (xs++ys) stop) : ∃ mid, Follows next start xs mid ∧ Follows next mid ys stop := by
  induction xs generalizing start with
  | nil => exact ⟨start,rfl,h⟩
  | cons a xs ih =>
    obtain ⟨mid,hX,hY⟩ := ih h.2
    exact ⟨mid,⟨h.1,hX⟩,hY⟩

private theorem follows_length_determines_list {next : Fin k → Fin k} {start endX endY : Fin k}
    {xs ys : List (Fin k)} (hX : Follows next start xs endX) (hY : Follows next start ys endY)
    (hLen : xs.length = ys.length) : xs = ys := by
  induction xs generalizing ys start with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hLen
    | cons b ys =>
      have hHead := hX.1.trans hY.1.symm
      subst b
      exact congrArg (List.cons a) (ih hX.2 hY.2 (by simpa using hLen))

theorem follows_cyclic_rotation_of_members {next : Fin k → Fin k} {a b : Fin k} {xs ys : List (Fin k)}
    (hX : Follows next a xs a) (hY : Follows next b ys b) (hNonempty : xs ≠ [])
    (hx : xs.Nodup) (hy : ys.Nodup) (hSame : ∀ d, d ∈ xs ↔ d ∈ ys) : CyclicRotation xs ys := by
  have hA : a ∈ xs := by
    cases xs with
    | nil => exact (hNonempty rfl).elim
    | cons c rest => rw [← hX.1]; exact List.mem_cons_self
  obtain ⟨lead,suffix,he⟩ := List.mem_iff_append.mp ((hSame a).mp hA)
  have hY' : Follows next b (lead ++ a :: suffix) b := he ▸ hY
  obtain ⟨mid,hPrefix,hSuffix⟩ := follows_split hY'
  have hMid : a = mid := hSuffix.1
  subst mid
  have hCycle := follows_append hSuffix hPrefix
  have hPerm := (List.perm_ext_iff_of_nodup hx hy).mpr hSame
  have hLen : xs.length = ((a :: suffix) ++ lead).length := by
    rw [hPerm.length_eq,he]
    simp only [List.length_append,Nat.add_comm (lead.length)]
  exact ⟨lead,a :: suffix,he,follows_length_determines_list hX hCycle hLen⟩

private theorem local_orbit_nodup {α : Type} {rows : List (List α)} (h : rows.flatten.Nodup) {row : List α}
    (hr : row ∈ rows) : row.Nodup := by
  induction rows with
  | nil => cases hr
  | cons head rest ih =>
    obtain ⟨hHead,hRest,_⟩ := List.nodup_append.mp h
    rcases List.mem_cons.mp hr with rfl | hh
    · exact hHead
    · exact ih hRest hh

private theorem rows_eq_of_common_member {α : Type} {rows : List (List α)} (h : rows.flatten.Nodup)
    {left right : List α} (hL : left ∈ rows) (hR : right ∈ rows) {a : α} (haL : a ∈ left) (haR : a ∈ right) : left = right := by
  induction rows with
  | nil => cases hL
  | cons row tail ih =>
    obtain ⟨_,hTail,hDisjoint⟩ := List.nodup_append.mp h
    rcases List.mem_cons.mp hL with rfl | hLTail <;> rcases List.mem_cons.mp hR with rfl | hRTail
    · rfl
    · exact (hDisjoint a haL a (List.mem_flatten.mpr ⟨right,hRTail,haR⟩) rfl).elim
    · exact (hDisjoint a haR a (List.mem_flatten.mpr ⟨left,hLTail,haL⟩) rfl).elim
    · exact ih hTail hLTail hRTail

theorem extracted_cycle_rotation_unique (P : Input n) (edges : Edges n m) (face : List (Dart m))
    (hNonempty : face ≠ []) (hExists : ∃ row ∈ (extractFaceCycles P edges).out, CyclicRotation row face) :
    ∃! row, row ∈ (extractFaceCycles P edges).out ∧ CyclicRotation row face := by
  obtain ⟨row,hr,hRotate⟩ := hExists
  have hNo := (extractFaceCycles_verified P edges).1.nodup_iff.mpr (List.nodup_finRange _)
  refine ⟨row,⟨hr,hRotate⟩,?_⟩
  intro other hOther
  have hMem : ∃ d, d ∈ face := by
    cases face with
    | nil => exact (hNonempty rfl).elim
    | cons d rest => exact ⟨d,List.mem_cons_self⟩
  obtain ⟨d,hd⟩ := hMem
  exact rows_eq_of_common_member hNo hOther.1 hr ((hOther.2.mem_iff d).mpr hd) ((hRotate.mem_iff d).mpr hd)

theorem extracted_cycles_match_certified_order (P : Input n) (edges : Edges n m)
    (interior : List (List (Dart m))) (exterior : List (Dart m))
    (hNonempty : ∀ row ∈ exterior :: interior, row ≠ [])
    (hBoundaries : ∀ row ∈ exterior :: interior, ∀ a b, (b,a) ∈ clockwisePairs row → (faceNext P edges).out.get a = b)
    (hCovers : ∀ d : Dart m, ∃ row ∈ exterior :: interior, d ∈ row)
    (hSimple : ∀ row ∈ exterior :: interior, (row.map (source edges)).Nodup) :
    let output := (extractFaceCycles P edges).out
    (∀ row ∈ output, (row.map (source edges)).Nodup ∧
      ∃ face ∈ exterior :: interior, CyclicRotation row face) ∧
    (∀ face ∈ exterior :: interior, ∃ row ∈ output, CyclicRotation row face) := by
  intro output
  obtain ⟨hFits,hCoversFace⟩ := extracted_cycles_match_certified_boundaries P edges interior exterior
    hNonempty hBoundaries hCovers hSimple
  obtain ⟨hPerm,hEach,_⟩ := extractFaceCycles_verified P edges
  have hDartNo := hPerm.nodup_iff.mpr (List.nodup_finRange _)
  have hOrder (row : List (Dart m)) (hr : row ∈ output) (face : List (Dart m)) (hf : face ∈ exterior :: interior)
      (hm : ∀ d, d ∈ row ↔ d ∈ face) : CyclicRotation row face := by
    obtain ⟨hNonemptyRow,a,hA⟩ := hEach row hr
    obtain ⟨b,hB⟩ := follows_of_clockwise_pairs (faceNext P edges).out.get face (hNonempty face hf) (hBoundaries face hf)
    exact follows_cyclic_rotation_of_members hA hB hNonemptyRow (local_orbit_nodup hDartNo hr)
      ((hSimple face hf).of_map _) hm
  constructor
  · intro row hr
    obtain ⟨hNo,face,hf,hm⟩ := hFits row hr
    exact ⟨hNo,face,hf,hOrder row hr face hf hm⟩
  · intro face hf
    obtain ⟨row,hr,hm⟩ := hCoversFace face hf
    exact ⟨row,hr,hOrder row hr face hf hm⟩

end ConvexLean.PolygonVisibility.HalfEdge
