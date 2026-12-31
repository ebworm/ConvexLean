import ConvexLean.PolygonHalfEdgeLocalFace

namespace ConvexLean.PolygonVisibility.HalfEdge

noncomputable section

variable {k n m : Nat}

private theorem follows_of_successor_zip (next : Fin k → Fin k) (a stop : Fin k) (rest : List (Fin k))
    (h : ∀ u v, (v,u) ∈ (rest ++ [stop]).zip (a :: rest) → next u = v) :
    Follows next a (a :: rest) stop := by
  induction rest generalizing a with
  | nil => exact ⟨rfl,(h a stop (by simp)).symm⟩
  | cons b tail ih =>
    have hHead : next a = b := h a b (by simp)
    refine ⟨rfl,?_⟩
    rw [hHead]
    apply ih b
    intro u v hv
    exact h u v (List.mem_cons_of_mem _ hv)

theorem follows_of_clockwise_pairs (next : Dart m → Dart m) (row : List (Dart m)) (hNoEmpty : row ≠ [])
    (h : ∀ u v, (v,u) ∈ clockwisePairs row → next u = v) : ∃ s, Follows next s row s := by
  cases row with
  | nil => exact (hNoEmpty rfl).elim
  | cons a rest => exact ⟨a,follows_of_successor_zip next a a rest h⟩

private theorem follows_contains_start {next : Fin k → Fin k} {start stop : Fin k} {trail : List (Fin k)}
    (h : Follows next start trail stop) (hNonempty : trail ≠ []) : start ∈ trail := by
  cases trail with
  | nil => exact (hNonempty rfl).elim
  | cons a rest => rw [← h.1]; exact List.mem_cons_self

private theorem closed_trace_membership {next : Fin k → Fin k} (hi : Function.Injective next)
    {start : Fin k} {trail : List (Fin k)} (h : Follows next start trail start) (hNonempty : trail ≠ []) (d : Fin k) :
    next d ∈ trail ↔ d ∈ trail := by
  constructor
  · intro hd
    rcases h.start_or_predecessor hd with hStart | ⟨b,hb,he⟩
    · obtain ⟨b,hb,hEnd⟩ := h.last_to_stop hNonempty
      exact hi (hEnd.trans hStart.symm) ▸ hb
    · exact hi he ▸ hb
  · intro hd
    exact (h.successor_mem_or_stop hd).elim id (fun he => he.symm ▸ follows_contains_start h hNonempty)

private theorem follows_member_agrees {next : Fin k → Fin k} {start stop : Fin k} {trail : List (Fin k)}
    (h : Follows next start trail stop) {pred : Fin k → Prop} (hp : ∀ d, pred (next d) ↔ pred d)
    {d : Fin k} (hd : d ∈ trail) : pred d ↔ pred start := by
  induction trail generalizing start with
  | nil => cases hd
  | cons a rest ih =>
    rcases List.mem_cons.mp hd with he | hd
    · exact (he.trans h.1) ▸ Iff.rfl
    · exact (ih h.2 hd).trans ((hp a).trans (h.1 ▸ Iff.rfl))

theorem closed_traces_same_members_if_intersect (next : Fin k → Fin k) (hi : Function.Injective next)
    {a b : Fin k} {xs ys : List (Fin k)} (hx : Follows next a xs a) (hy : Follows next b ys b)
    {d : Fin k} (hX : d ∈ xs) (hY : d ∈ ys) : ∀ z, z ∈ xs ↔ z ∈ ys := by
  have hnX : xs ≠ [] := fun he => List.not_mem_nil (he ▸ hX)
  have hnY : ys ≠ [] := fun he => List.not_mem_nil (he ▸ hY)
  have hClosedX := closed_trace_membership hi hx hnX
  have hClosedY := closed_trace_membership hi hy hnY
  intro z
  constructor
  · intro hz
    have ha := (follows_member_agrees hx hClosedY hX).mp hY
    exact (follows_member_agrees hx hClosedY hz).mpr ha
  · intro hz
    have hb := (follows_member_agrees hy hClosedX hY).mp hX
    exact (follows_member_agrees hy hClosedX hz).mpr hb

private theorem nodup_of_flatten_member {α : Type} {rows : List (List α)} (hNo : rows.flatten.Nodup)
    {row : List α} (h : row ∈ rows) : row.Nodup := by
  induction rows with
  | nil => cases h
  | cons a rest ih =>
    obtain ⟨hHead,hRest,_⟩ := List.nodup_append.mp hNo
    rcases List.mem_cons.mp h with rfl | h
    · exact hHead
    · exact ih hRest h

/-- Complete conforming face certificates and the exterior walk identify
    the same dart orbits as the computed cycle extractor. -/
theorem extracted_cycles_match_certified_boundaries (P : Input n) (edges : Edges n m)
    (interior : List (List (Dart m))) (exterior : List (Dart m))
    (hNonempty : ∀ row ∈ exterior :: interior, row ≠ [])
    (hBoundaries : ∀ row ∈ exterior :: interior, ∀ a b, (b,a) ∈ clockwisePairs row → (faceNext P edges).out.get a = b)
    (hCovers : ∀ d : Dart m, ∃ row ∈ exterior :: interior, d ∈ row)
    (hSimple : ∀ row ∈ exterior :: interior, (row.map (source edges)).Nodup) :
    let output := (extractFaceCycles P edges).out
    (∀ row ∈ output, (row.map (source edges)).Nodup ∧
      ∃ face ∈ exterior :: interior, ∀ d, d ∈ row ↔ d ∈ face) ∧
    (∀ face ∈ exterior :: interior, ∃ row ∈ output, ∀ d, d ∈ row ↔ d ∈ face) := by
  intro output
  let next := (faceNext P edges).out.get
  have hi := (faceNext_bijective P edges).1
  obtain ⟨hPerm,hEach,_⟩ := extractFaceCycles_verified P edges
  have hOrbit (row : List (Dart m)) (hr : row ∈ output) (face : List (Dart m)) (hf : face ∈ exterior :: interior)
      (d : Dart m) (hdR : d ∈ row) (hdF : d ∈ face) : ∀ z, z ∈ row ↔ z ∈ face := by
    obtain ⟨_,s,hTrace⟩ := hEach row hr
    obtain ⟨t,hBoundary⟩ := follows_of_clockwise_pairs next face (hNonempty face hf) (hBoundaries face hf)
    exact closed_traces_same_members_if_intersect next hi hTrace hBoundary hdR hdF
  constructor
  · intro row hr
    obtain ⟨hNonempty,s,hTrace⟩ := hEach row hr
    have hs := follows_contains_start hTrace hNonempty
    obtain ⟨face,hf,hFaceMem⟩ := hCovers s
    have hMatch := hOrbit row hr face hf s hs hFaceMem
    have hDartsNodup := nodup_of_flatten_member ((hPerm.nodup_iff).mpr (List.nodup_finRange _)) hr
    refine ⟨hDartsNodup.map_on ?_,face,hf,hMatch⟩
    intro a ha b hb he
    exact List.inj_on_of_nodup_map (hSimple face hf) ((hMatch a).mp ha) ((hMatch b).mp hb) he
  · intro face hf
    obtain ⟨s,hBoundary⟩ := follows_of_clockwise_pairs next face (hNonempty face hf) (hBoundaries face hf)
    have hFaceMem := follows_contains_start hBoundary (hNonempty face hf)
    have hFlat : s ∈ output.flatten := hPerm.mem_iff.mpr (List.mem_finRange _)
    obtain ⟨row,hr,hRow⟩ := List.mem_flatten.mp hFlat
    exact ⟨row,hr,hOrbit row hr face hf s hRow hFaceMem⟩

end
end ConvexLean.PolygonVisibility.HalfEdge
