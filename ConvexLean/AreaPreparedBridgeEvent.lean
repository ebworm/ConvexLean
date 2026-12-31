import ConvexLean.AreaPreparedTiedFace
import ConvexLean.AreaBridgeDirection

/-! Collect and order both tied faces, then compute the outgoing bridge by
the linear two-dimensional tangent scan. Two successive stamps reuse the
same indexed mark storage. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

structure TiedFaceCertificate {n : Nat} (eligible : Fin n → Bool) (neighbors : Fin n → List (Fin n))
    (start : Fin n) where
  face : Finset (Fin n)
  startValid : eligible start = true
  sites : ∀ v, eligible v = true ↔ v ∈ face
  connected : ∀ v, eligible v = true →
    Relation.ReflTransGen (fun a b => b ∈ neighbors a ∧ eligible b = true) start v
  rowSites : ∀ a ∈ face, ∀ b ∈ neighbors a, b ∈ face
  rowDegree : ∀ a ∈ face, (neighbors a).length ≤ 2
  rowNodup : ∀ a ∈ face, (neighbors a).Nodup
  noSelf : ∀ a ∈ face, a ∉ neighbors a
  reverse : ∀ a ∈ face, ∀ b ∈ neighbors a, a ∈ neighbors b
  smaller : ∀ minimum ∈ face, (∀ v ∈ face, minimum ≤ v) →
    ∀ v ∈ face, v ≠ minimum → ∃ p ∈ neighbors v, p < v

structure PreparedBridgeEvent (n : Nat) where
  marks : Array Nat
  leftSites : List (Fin n)
  rightSites : List (Fin n)
  outgoing : Option (SpatialBridge (Fin n))

def prepareBridgeEvent {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (marks : Array Nat) (left right : Fin n) : Counted (PreparedBridgeEvent n) :=
  let a := prepareOrderedTiedFace stamp leftEligible neighbors marks left
  let b := prepareOrderedTiedFace (stamp + 1) rightEligible neighbors a.out.marks right
  let bridge := prepareBridgeDirection lift hX isLeft (a.out.sites ++ b.out.sites)
  ⟨⟨b.out.marks, a.out.sites, b.out.sites, bridge.out⟩,
    a.steps + b.steps + bridge.steps + 8 * a.out.sites.length + 24⟩

theorem prepareBridgeEvent_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (marks : Array Nat) (left right : Fin n)
    (hSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (L : TiedFaceCertificate leftEligible neighbors left) (R : TiedFaceCertificate rightEligible neighbors right)
    (hSep : ∀ a ∈ L.face, ∀ b ∈ R.face, a < b)
    (hSide : ∀ v ∈ L.face ∪ R.face, isLeft v = true ↔ v ∈ L.face) :
    let event := prepareBridgeEvent lift hX stamp isLeft leftEligible rightEligible neighbors marks left right
    event.out.outgoing.isSome = true ∧
      SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1
        (event.out.leftSites ++ event.out.rightSites) L.face R.face event.out.outgoing ∧
      event.steps ≤ 340 * (L.face.card + R.face.card) + 196 ∧
      event.out.marks.size = n ∧ ∀ v : Fin n, event.out.marks.getD v.val 0 < stamp + 2 := by
  let a := prepareOrderedTiedFace stamp leftEligible neighbors marks left
  let b := prepareOrderedTiedFace (stamp + 1) rightEligible neighbors a.out.marks right
  obtain ⟨hLeftOrd, hLeftSet, hLeftTime, hLeftMarks, hNext⟩ := prepareOrderedTiedFace_verified stamp
    leftEligible neighbors marks left L.face hSize hFresh L.startValid L.sites L.connected L.rowSites
    L.rowDegree L.rowNodup L.noSelf L.reverse L.smaller
  obtain ⟨hRightOrd, hRightSet, hRightTime, hRightMarks, hLast⟩ := prepareOrderedTiedFace_verified (stamp + 1)
    rightEligible neighbors a.out.marks right R.face hLeftMarks hNext R.startValid R.sites R.connected R.rowSites
    R.rowDegree R.rowNodup R.noSelf R.reverse R.smaller
  change a.out.sites.toFinset = L.face at hLeftSet
  change b.out.sites.toFinset = R.face at hRightSet
  let sites := a.out.sites ++ b.out.sites
  let bridge := prepareBridgeDirection lift hX isLeft sites
  have hOrder : sites.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hLeftOrd, hRightOrd, fun u hu v hv => ?_⟩
    exact hSep u (hLeftSet ▸ List.mem_toFinset.mpr hu) v (hRightSet ▸ List.mem_toFinset.mpr hv)
  have hSet : sites.toFinset = L.face ∪ R.face := by simp [sites, List.toFinset_append, hLeftSet, hRightSet]
  have hBridge := prepareBridgeDirection_correct lift hX isLeft sites L.face R.face hOrder hSet hSep
    (fun v hv => hSide v (hSet ▸ List.mem_toFinset.mpr hv))
  have hSome : bridge.out.isSome = true := by
    change SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 sites L.face R.face bridge.out at hBridge
    cases he : bridge.out with
    | none =>
      rw [he] at hBridge
      change L.face = ∅ ∨ R.face = ∅ at hBridge
      rcases hBridge with hL | hR
      · exact (Finset.notMem_empty left (hL ▸ (L.sites left).mp L.startValid)).elim
      · exact (Finset.notMem_empty right (hR ▸ (R.sites right).mp R.startValid)).elim
    | some bridge => rfl
  have hA : a.out.sites.length = L.face.card := by
    rw [← List.toFinset_card_of_nodup (hLeftOrd.imp (fun h => h.ne)), hLeftSet]
  have hB : b.out.sites.length = R.face.card := by
    rw [← List.toFinset_card_of_nodup (hRightOrd.imp (fun h => h.ne)), hRightSet]
  have hCost := prepareBridgeDirection_steps lift hX isLeft sites
  change bridge.steps ≤ 152 * sites.length + 44 at hCost
  dsimp only [sites] at hCost
  rw [List.length_append, hA, hB] at hCost
  change a.steps ≤ 180 * L.face.card + 64 at hLeftTime
  change b.steps ≤ 180 * R.face.card + 64 at hRightTime
  refine ⟨hSome, hBridge, ?_, hRightMarks, hLast⟩
  change a.steps + b.steps + bridge.steps + 8 * a.out.sites.length + 24 ≤ _
  omega

end ConvexLean.AreaEnvelope
