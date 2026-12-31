import ConvexLean.AreaUpperCull
import ConvexLean.AreaBucketUpperInput

/-! Export a hull built on a retained envelope through the original physical records. -/
namespace ConvexLean.AreaBuckets

open AreaEnvelope

private theorem covered_neighbor {S T : Set Lift} (cover : UpperEnvelopeCovered S T)
    (hFinite : T.Finite) (hSub : T ⊆ S) (hX : Set.InjOn (fun z : Lift => z.1.1) S)
    {u v : Lift} (hu : u ∈ T) (hv : v ∈ S) (hNe : v ≠ u) (hEdge : UpperHullEdge S u v) : v ∈ T := by
  by_contra hNo
  obtain ⟨q, hQ⟩ := hEdge
  have hStrict : StrictSupport T u q := by
    intro w hw hwNe
    exact (hQ w (hSub hw)).1.lt_of_ne (fun he => ((hQ w (hSub hw)).2.mp he).elim hwNe (fun e => hNo (e ▸ hw)))
  have hFull := cover.strictSupport hFinite hX (hSub hu) hStrict
  exact (hFull v hv hNe).ne ((hQ v hv).2.mpr (Or.inr rfl))

def UpperHullOutput.extendEnvelope {original retained : List Write} (hull : UpperHullOutput retained)
    (hOriginal : ∀ w ∈ retained, w ∈ original) (good : UpperBucketSites original)
    (cover : UpperEnvelopeCovered (liftedSites original) (liftedSites retained)) : UpperHullOutput original := by
  have hSub : liftedSites retained ⊆ liftedSites original := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hOriginal w hw, rfl⟩
  have hRetainedFinite := liftedSites_finite retained
  refine ⟨hull.rows, fun row h => hOriginal _ (hull.fromInput row h), ?_, ?_, hull.distinctRows, hull.neighborsNodup, ?_⟩
  · intro row hr
    exact cover.strictSupport hRetainedFinite good.distinctX (hSub (hull.row_site hr)) (hull.strict row hr)
  · intro z hz hStrict
    obtain ⟨q, hq⟩ := hStrict
    obtain ⟨v, hv, hV⟩ := cover q
    have he : v = z := by
      by_contra hn
      exact (not_lt_of_ge (hV z hz)) (hq v (hSub hv) hn)
    exact hull.completeSites z (he ▸ hv) ⟨q, fun u hu he => hq u (hSub hu) he⟩
  · intro row hr z
    have hu := hull.row_site hr
    have transfer (hz : z ∈ liftedSites retained) (hNe : z ≠ row.site.lift) :
        UpperHullEdge (liftedSites original) row.site.lift z ↔ UpperHullEdge (liftedSites retained) row.site.lift z :=
      upperHullEdge_of_envelopeCovered cover hRetainedFinite hSub hu hz
        (fun he => hNe (good.distinctX (hSub hz) (hSub hu) he.symm))
        (fun w hw hwu hwz => good.noncollinear row.site.lift (hSub hu) z (hSub hz) w hw hNe hwu hwz.symm)
    constructor
    · intro h
      obtain ⟨hz, hn, he⟩ := (hull.neighborsExact row hr z).mp h
      exact ⟨hSub hz, hn, (transfer hz hn).mpr he⟩
    · rintro ⟨hz, hn, he⟩
      have hKeep := covered_neighbor cover hRetainedFinite hSub good.distinctX hu hz hn he
      exact (hull.neighborsExact row hr z).mpr ⟨hKeep, hn, (transfer hKeep hn).mp he⟩

end ConvexLean.AreaBuckets
