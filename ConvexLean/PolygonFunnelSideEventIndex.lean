import ConvexLean.PolygonFunnelGeometricBatchStep

/-! The mathematical event inventory supplies the termination and
output-sensitive cost bounds for a side. It is not constructed by the scan. -/

namespace ConvexLean.PolygonVisibility.ParentJournal

noncomputable section

open scoped Classical

variable {n : ℕ} {P : Input n} {R : Set Point}

def sideEventIndex (trees : ∀ v : Fin n, RootPaths P R v) (e : Fin n × Fin n)
    (hFinite : (sideVisibilityEvents trees e).Finite) (lo : ℝ) : Finset (ℝ × Fin n) :=
  hFinite.toFinset.filter (fun ev => lo < ev.1)

theorem mem_sideEventIndex {trees : ∀ v : Fin n, RootPaths P R v} {e : Fin n × Fin n}
    {hFinite : (sideVisibilityEvents trees e).Finite} {lo t : ℝ} {v : Fin n} :
    (t,v) ∈ sideEventIndex trees e hFinite lo ↔
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e t) ∧ lo < t := by
  simp only [sideEventIndex,Finset.mem_filter,Set.Finite.mem_toFinset,sideVisibilityEvents,Set.mem_setOf_eq,← and_assoc]

theorem sideEventIndex_isEmpty_iff {trees : ∀ v : Fin n, RootPaths P R v} {e : Fin n × Fin n}
    {hFinite : (sideVisibilityEvents trees e).Finite} {lo : ℝ} (hLo : 0 ≤ lo) :
    sideEventIndex trees e hFinite lo = ∅ ↔ ∀ v r, r ∈ Set.Ioo lo 1 →
      ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r) := by
  constructor
  · intro hEmpty v r hr hEvent
    have hMem := (mem_sideEventIndex (hFinite := hFinite)).mpr ⟨⟨hLo.trans_lt hr.1,hr.2⟩,hEvent,hr.1⟩
    rw [hEmpty] at hMem
    exact Finset.notMem_empty _ hMem
  · intro hNo
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨r,v⟩ hMem
    obtain ⟨hr,hEvent,hAfter⟩ := mem_sideEventIndex.mp hMem
    exact hNo v r ⟨hAfter,hr.2⟩ hEvent

theorem sideEventIndex_first {trees : ∀ v : Fin n, RootPaths P R v} {e : Fin n × Fin n}
    {hFinite : (sideVisibilityEvents trees e).Finite} {lo : ℝ} (hLo : 0 ≤ lo)
    (hNonempty : (sideEventIndex trees e hFinite lo).Nonempty) :
    ∃ hi ∈ Set.Ioo lo 1, (∃ v, (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi)) ∧
      ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r) := by
  obtain ⟨⟨hi,v⟩,hFound,hMin⟩ := (sideEventIndex trees e hFinite lo).exists_min_image Prod.fst hNonempty
  obtain ⟨hHi,hEvent,hAfter⟩ := mem_sideEventIndex.mp hFound
  refine ⟨hi,⟨hAfter,hHi.2⟩,⟨v,hEvent⟩,?_⟩
  intro u r hr he
  have hPresent := (mem_sideEventIndex (hFinite := hFinite)).mpr ⟨⟨hLo.trans_lt hr.1,hr.2.trans hHi.2⟩,he,hr.1⟩
  exact hr.2.not_ge (hMin (r,u) hPresent)

theorem sideEventIndex_has_gap_above {trees : ∀ v : Fin n, RootPaths P R v} {e : Fin n × Fin n}
    {hFinite : (sideVisibilityEvents trees e).Finite} {hi : ℝ} (hHi : hi ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ upper > hi, upper ≤ 1 ∧ ∀ v r, r ∈ Set.Ioo hi upper →
      ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r) := by
  by_cases hFuture : (sideEventIndex trees e hFinite hi).Nonempty
  · obtain ⟨upper,hUpper,_,hNo⟩ := sideEventIndex_first hHi.1.le hFuture
    exact ⟨upper,hUpper.1,hUpper.2.le,hNo⟩
  · have hEmpty : sideEventIndex trees e hFinite hi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFuture
    exact ⟨1,hHi.2,le_rfl,(sideEventIndex_isEmpty_iff hHi.1.le).mp hEmpty⟩

theorem sideEventIndex_card_le (trees : ∀ v : Fin n, RootPaths P R v) (S : PolygonSides P R)
    (hLeft : S.LeftNeighborhood) (hCompact : IsCompact R) (hOutside : IsPreconnected Rᶜ)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (he : e ∈ S.sides) (hFinite : (sideVisibilityEvents trees e).Finite) (lo : ℝ) :
    (sideEventIndex trees e hFinite lo).card ≤ n*n := by
  let label (pair : Fin n × Fin n) : ℝ × Fin n :=
    match (raySideIntersection (P.pt pair.1) (P.pt pair.2) (P.pt e.1) (P.pt e.2)).out with
    | none => (0,pair.1)
    | some ray => (ray.1,pair.1)
  have hSubset : sideEventIndex trees e hFinite lo ⊆ (Finset.univ : Finset (Fin n × Fin n)).image label := by
    rintro ⟨t,v⟩ hEvent
    obtain ⟨hr,hAt,_⟩ := mem_sideEventIndex.mp hEvent
    obtain ⟨a,_,_,s,hHit,_⟩ := (boundaryVisibilityEvent_iff_reached_ray_candidate (trees v) S hLeft
      hCompact hOutside hGP hX he hr).mp hAt
    exact Finset.mem_image.mpr ⟨(v,a),Finset.mem_univ _,by simp [label,hHit]⟩
  exact (Finset.card_le_card hSubset).trans (Finset.card_image_le.trans_eq (by simp))

theorem sideEventIndex_step_card (trees : ∀ v : Fin n, RootPaths P R v)
    (hGP : Projection.GeneralPosition P) (hX : Function.Injective fun u => (P.pt u).1)
    {e : Fin n × Fin n} (hFinite : (sideVisibilityEvents trees e).Finite) {lo hi : ℝ} (hLo : lo < hi)
    (hHi : hi ∈ Set.Ioo (0 : ℝ) 1)
    (hNo : ∀ v r, r ∈ Set.Ioo lo hi → ¬ (trees v).BoundaryVisibilityEvent (boundarySidePoint P e r))
    (events : List (MovingWindowEvent n)) (hDistinct : events.Nodup)
    (hReal : ∀ hit ∈ events, RealizedSideWindow trees e hi hit)
    (hCover : ∀ v, (trees v).BoundaryVisibilityEvent (boundarySidePoint P e hi) → ∃ hit ∈ events, hit.target = v) :
    (sideEventIndex trees e hFinite lo).card = events.length+(sideEventIndex trees e hFinite hi).card := by
  let key (hit : MovingWindowEvent n) := (hi,hit.target)
  let current := events.toFinset.image key
  let future := sideEventIndex trees e hFinite hi
  have hDisjoint : Disjoint current future := by
    apply Finset.disjoint_left.mpr
    intro x hh hFuture
    obtain ⟨hit,_,rfl⟩ := Finset.mem_image.mp hh
    exact lt_irrefl _ (mem_sideEventIndex.mp hFuture).2.2
  have hUnion : sideEventIndex trees e hFinite lo = current ∪ future := by
    ext x
    obtain ⟨r,v⟩ := x
    constructor
    · intro hh
      obtain ⟨hr,hAt,hFuture⟩ := mem_sideEventIndex.mp hh
      rcases lt_trichotomy r hi with hBefore | hNow | hLater
      · exact (hNo v r ⟨hFuture,hBefore⟩ hAt).elim
      · subst r
        obtain ⟨hit,hMem,hTarget⟩ := hCover v hAt
        apply Finset.mem_union_left _
        exact Finset.mem_image.mpr ⟨hit,List.mem_toFinset.mpr hMem,Prod.ext rfl hTarget⟩
      · exact Finset.mem_union_right _ (mem_sideEventIndex.mpr ⟨hr,hAt,hLater⟩)
    · intro hh
      rcases Finset.mem_union.mp hh with hCurrent | hFuture
      · obtain ⟨hit,hMem,he⟩ := Finset.mem_image.mp hCurrent
        have hRealized := hReal hit (List.mem_toFinset.mp hMem)
        change (hi,hit.target) = (r,v) at he
        rw [← he]
        exact mem_sideEventIndex.mpr ⟨hHi,hRealized.actual,hLo⟩
      · obtain ⟨hr,hAt,hLater⟩ := mem_sideEventIndex.mp hFuture
        exact mem_sideEventIndex.mpr ⟨hr,hAt,hLo.trans hLater⟩
  have hInj : Set.InjOn key (events.toFinset : Set (MovingWindowEvent n)) := by
    intro u hu v hv he
    by_contra hNe
    exact (RealizedSideWindow.disjoint trees hGP hX hNe (hReal u (List.mem_toFinset.mp hu))
      (hReal v (List.mem_toFinset.mp hv))).1 (congrArg Prod.snd he)
  have hCard : current.card = events.length := by
    rw [show current = events.toFinset.image key from rfl,Finset.card_image_of_injOn hInj,List.toFinset_card_of_nodup hDistinct]
  rw [hUnion,Finset.card_union_of_disjoint hDisjoint,hCard]

end

end ConvexLean.PolygonVisibility.ParentJournal
