import ConvexLean.PolygonFunnelConformingLinks

/-! The indexed neighbor table stores exactly the links of the raw sorted
triangle edge occurrences. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open scoped Classical

noncomputable section

variable {n faces : ℕ}

private theorem get_set_link (links : LinkTable faces) (written read : Entry faces)
    (value : Option (Entry faces)) :
    (links.set written.address.val value written.address.isLt).get read.address =
      if written = read then value else links.get read.address := by
  classical
  by_cases hEq : written = read
  · subst written
    rw [if_pos rfl]
    exact Vector.getElem_set_self read.address.isLt
  · rw [if_neg hEq]
    exact Vector.getElem_set_ne written.address.isLt read.address.isLt
      (fun he => hEq (Entry.address_injective (Fin.ext he)))

private def linksTouch (xs : List (EdgeOccurrence n faces × EdgeOccurrence n faces))
    (i : Entry faces) : Prop := ∃ a b, (a,b) ∈ xs ∧ (a.entry = i ∨ b.entry = i)

/-- If every recorded write at an address has the same value, the resulting
lookup has that value. The initial value suffices if there are no writes. -/
theorem writeDualLinks_get_uniform {xs : List (EdgeOccurrence n faces × EdgeOccurrence n faces)}
    (i : Entry faces) (value : Option (Entry faces)) (links : LinkTable faces)
    (hCompatible : ∀ a b, (a,b) ∈ xs →
      (a.entry = i → some b.entry = value) ∧ (b.entry = i → some a.entry = value))
    (hReady : links.get i.address = value ∨ linksTouch xs i) :
    (writeDualLinks xs links).out.get i.address = value := by
  classical
  induction xs generalizing links with
  | nil =>
    simpa [writeDualLinks,linksTouch] using hReady
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    let withA := links.set a.entry.address.val (some b.entry) a.entry.address.isLt
    let withBoth := withA.set b.entry.address.val (some a.entry) b.entry.address.isLt
    change (writeDualLinks rest withBoth).out.get i.address = value
    apply ih withBoth
    · exact fun c d h => hCompatible c d (List.mem_cons_of_mem _ h)
    · have hNow := hCompatible a b List.mem_cons_self
      by_cases hB : b.entry = i
      · refine Or.inl ?_
        dsimp only [withBoth]
        rw [get_set_link,if_pos hB]
        exact hNow.2 hB
      by_cases hA : a.entry = i
      · have hFirst : withA.get i.address = value := by
          dsimp only [withA]
          rw [get_set_link,if_pos hA]
          exact hNow.1 hA
        refine Or.inl ?_
        dsimp only [withBoth]
        rw [get_set_link,if_neg hB,hFirst]
      have hPreserved : withBoth.get i.address = links.get i.address := by
        dsimp only [withBoth,withA]
        rw [get_set_link,if_neg hB,get_set_link,if_neg hA]
      rcases hReady with h | ⟨c,d,hMember,hTouch⟩
      · exact Or.inl (hPreserved.trans h)
      · rcases List.mem_cons.mp hMember with hAt | hRest
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hAt
          exact False.elim (hTouch.elim hA hB)
        · exact Or.inr ⟨c,d,hRest,hTouch⟩

/-- Shared unordered endpoints correspond to matching raw incidence records. -/
def RawTriangles.sharedEdge (triangles : RawTriangles n faces) (source target : Entry faces) : Prop :=
  (triangles.occurrence source).key = (triangles.occurrence target).key

private theorem occurrence_eq_of_entry_eq (triangles : RawTriangles n faces)
    {e : EdgeOccurrence n faces} (he : e ∈ triangles.occurrences.out) {entry : Entry faces}
    (hEq : e.entry = entry) : e = triangles.occurrence entry := by
  obtain ⟨i,hi⟩ := (triangles.mem_occurrences e).mp he
  rw [hi] at hEq
  have hAddr : i = entry := hEq
  exact hi.trans (congrArg triangles.occurrence hAddr)

def buildLinks (triangles : RawTriangles n faces) : LinkTable faces :=
  (writeDualLinks (dualLinks triangles.occurrences.out).out (Vector.replicate (3*faces) none)).out

/-- At an interior edge the raw link table returns its unique other
incident entry. -/
theorem RawTriangles.buildLinks_get_shared (triangles : RawTriangles n faces) {source target : Entry faces}
    (hDistinct : source ≠ target) (hShared : triangles.sharedEdge source target)
    (hOnly : ∀ e, triangles.sharedEdge source e → e = source ∨ e = target) :
    (buildLinks triangles).get source.address = some target := by
  let raw := triangles.occurrences.out
  let e := triangles.occurrence source
  let f := triangles.occurrence target
  have he : e ∈ raw := (triangles.mem_occurrences e).mpr ⟨source,rfl⟩
  have hf : f ∈ raw := (triangles.mem_occurrences f).mpr ⟨target,rfl⟩
  have hNe : e ≠ f := fun h => hDistinct (congrArg EdgeOccurrence.entry h)
  have hOnlyRaw (x : EdgeOccurrence n faces) (hx : x ∈ raw) (hKey : x.key = e.key) :
      x = e ∨ x = f := by
    obtain ⟨i,hi⟩ := (triangles.mem_occurrences x).mp hx
    have hMatch : triangles.sharedEdge source i := hKey.symm.trans (congrArg EdgeOccurrence.key hi)
    rcases hOnly i hMatch with h | h
    · exact Or.inl (hi.trans (congrArg triangles.occurrence h))
    · exact Or.inr (hi.trans (congrArg triangles.occurrence h))
  have hReported := dualLinks_pair_complete triangles.occurrences_nodup he hf hNe hShared hOnlyRaw
  have hWrites : linksTouch (dualLinks raw).out source := hReported.elim
    (fun h => ⟨e,f,h,Or.inl rfl⟩) (fun h => ⟨f,e,h,Or.inr rfl⟩)
  apply writeDualLinks_get_uniform source (some target) _ _ (Or.inr hWrites)
  intro a b hLink
  obtain ⟨ha,hb,hCode⟩ := dualLinks_pair_sound hLink
  have hApart := dualLinks_pair_distinct triangles.occurrences_nodup hLink
  constructor
  · intro hAddr
    have hAE : a = e := occurrence_eq_of_entry_eq triangles ha hAddr
    have hBE := hOnlyRaw b hb (hCode.symm.trans (congrArg EdgeOccurrence.key hAE))
    have hBF := hBE.resolve_left (fun h => hApart (hAE.trans h.symm))
    exact congrArg some (congrArg EdgeOccurrence.entry hBF)
  · intro hAddr
    have hBE : b = e := occurrence_eq_of_entry_eq triangles hb hAddr
    have hAE := hOnlyRaw a ha (hCode.trans (congrArg EdgeOccurrence.key hBE))
    have hAF := hAE.resolve_left (fun h => hApart (h.trans hBE.symm))
    exact congrArg some (congrArg EdgeOccurrence.entry hAF)

/-- A boundary edge with no other incidence keeps the empty neighbor slot. -/
theorem RawTriangles.buildLinks_get_boundary (triangles : RawTriangles n faces) (source : Entry faces)
    (hOnly : ∀ e, triangles.sharedEdge source e → e = source) :
    (buildLinks triangles).get source.address = none := by
  refine writeDualLinks_get_uniform source none _ ?_ (Or.inl ?_)
  · intro a b hLink
    obtain ⟨ha,hb,hCode⟩ := dualLinks_pair_sound hLink
    have hApart := dualLinks_pair_distinct triangles.occurrences_nodup hLink
    constructor
    · intro hAddr
      have hAE := occurrence_eq_of_entry_eq triangles ha hAddr
      have hKey : triangles.sharedEdge source b.entry := (congrArg EdgeOccurrence.key hAE).symm.trans
        (hCode.trans (congrArg EdgeOccurrence.key (occurrence_eq_of_entry_eq triangles hb rfl)))
      have hBE := occurrence_eq_of_entry_eq triangles hb (hOnly b.entry hKey)
      exact (hApart (hAE.trans hBE.symm)).elim
    · intro hAddr
      have hBE := occurrence_eq_of_entry_eq triangles hb hAddr
      have hKey : triangles.sharedEdge source a.entry := (congrArg EdgeOccurrence.key hBE).symm.trans
        (hCode.symm.trans (congrArg EdgeOccurrence.key (occurrence_eq_of_entry_eq triangles ha rfl)))
      have hAE := occurrence_eq_of_entry_eq triangles ha (hOnly a.entry hKey)
      exact (hApart (hAE.trans hBE.symm)).elim
  · simp [Vector.get]

/-- The counted raw directory displays the certified neighbor slots in
the correct cyclic order. -/
theorem RawTriangles.buildDirectory_lookup (triangles : RawTriangles n faces) (entry : Entry faces) :
    let row := (buildDirectory triangles).out.find entry
    let next := finRotate 3 entry.incoming
    row.opposite = (triangles.get entry.face).get entry.incoming ∧
      row.left = (buildLinks triangles).get (Entry.address ⟨entry.face,finRotate 3 next⟩) ∧
      row.right = (buildLinks triangles).get (Entry.address ⟨entry.face,next⟩) :=
  find_directoryFromLinks triangles (buildLinks triangles) entry

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
