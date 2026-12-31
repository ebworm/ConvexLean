import ConvexLean.AreaIndexedFaceCache
import ConvexLean.AreaPreparedBridgeEvent

/-! Collect both child contact graphs through their physical boundary
cursors, retain the exact candidate rows, and compute the outgoing bridge. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

open Cost (Counted)

private def TiedFaceCertificate.withRows {n : Nat} {eligible : Fin n → Bool} {old : Fin n → List (Fin n)}
    {start : Fin n} (cert : TiedFaceCertificate eligible old start) (new : Fin n → List (Fin n))
    (hRows : ∀ v, eligible v = true → new v = old v) : TiedFaceCertificate eligible new start := by
  refine ⟨cert.face, cert.startValid, cert.sites, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hPath := cert.connected v hv
    have hTransport (w : Fin n) (path : Relation.ReflTransGen (fun a b => b ∈ old a ∧ eligible b = true) start w) :
        eligible w = true ∧ Relation.ReflTransGen (fun a b => b ∈ new a ∧ eligible b = true) start w := by
      induction path with
      | refl => exact ⟨cert.startValid, Relation.ReflTransGen.refl⟩
      | @tail a b path he ih =>
        exact ⟨he.2, ih.2.tail ⟨(hRows a ih.1).symm ▸ he.1, he.2⟩⟩
    exact (hTransport v hPath).2
  · intro a ha b hb
    rw [hRows a ((cert.sites a).mpr ha)] at hb
    exact cert.rowSites a ha b hb
  · intro a ha
    rw [hRows a ((cert.sites a).mpr ha)]
    exact cert.rowDegree a ha
  · intro a ha
    rw [hRows a ((cert.sites a).mpr ha)]
    exact cert.rowNodup a ha
  · intro a ha
    rw [hRows a ((cert.sites a).mpr ha)]
    exact cert.noSelf a ha
  · intro a ha b hb
    rw [hRows a ((cert.sites a).mpr ha)] at hb
    have hbFace := cert.rowSites a ha b hb
    rw [hRows b ((cert.sites b).mpr hbFace)]
    exact cert.reverse a ha b hb
  · intro minimum hm hMin v hv hNe
    rw [hRows v ((cert.sites v).mpr hv)]
    exact cert.smaller minimum hm hMin v hv hNe

structure IndexedBridgeEvent (n : Nat) where
  cursors : Array (BoundaryCursorData (Fin n))
  contacts : Array (List (Fin n))
  event : PreparedBridgeEvent n

def prepareIndexedBridgeEvent {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (left right : Fin n) : Counted (IndexedBridgeEvent n) :=
  let first := collectIndexedTiedFace y stamp leftEligible cursors contacts marks left
  let second := collectIndexedTiedFace y (stamp + 1) rightEligible first.out.cursors first.out.contacts first.out.face.marks right
  let event := prepareBridgeEvent lift hX (stamp + 2) isLeft leftEligible rightEligible
    (fun i => second.out.contacts.getD i.val []) second.out.face.marks left right
  ⟨⟨second.out.cursors, second.out.contacts, event.out⟩, first.steps + second.steps + event.steps + 24⟩

theorem prepareIndexedBridgeEvent_verified {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (left right : Fin n) (hCursorSize : cursors.size = n) (hContactSize : contacts.size = n)
    (hMarkSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (L : TiedFaceCertificate leftEligible (boundaryContactRow cursors y leftEligible) left)
    (R : TiedFaceCertificate rightEligible
      (boundaryContactRow (collectIndexedTiedFace y stamp leftEligible cursors contacts marks left).out.cursors y rightEligible) right)
    (hDisjoint : ∀ v, leftEligible v = true → rightEligible v ≠ true)
    (hSep : ∀ a ∈ L.face, ∀ b ∈ R.face, a < b)
    (hSide : ∀ v ∈ L.face ∪ R.face, isLeft v = true ↔ v ∈ L.face) :
    let result := prepareIndexedBridgeEvent lift hX y stamp isLeft leftEligible rightEligible cursors contacts marks left right
    result.out.event.outgoing.isSome = true ∧
      SpatialBridge.Valid (bridgeDerivativeLift ∘ lift) 1 (result.out.event.leftSites ++ result.out.event.rightSites)
        L.face R.face result.out.event.outgoing ∧
      result.out.cursors.size = n ∧ result.out.contacts.size = n ∧ result.out.event.marks.size = n ∧
      (∀ v : Fin n, result.out.event.marks.getD v.val 0 < stamp + 4) ∧
      result.steps + 12 * indexedBoundaryWork n result.out.cursors ≤
        12 * indexedBoundaryWork n cursors + 624 * (L.face.card + R.face.card) + 252 := by
  let first := collectIndexedTiedFace y stamp leftEligible cursors contacts marks left
  let second := collectIndexedTiedFace y (stamp + 1) rightEligible first.out.cursors first.out.contacts first.out.face.marks right
  let cached (i : Fin n) := second.out.contacts.getD i.val []
  let event := prepareBridgeEvent lift hX (stamp + 2) isLeft leftEligible rightEligible cached second.out.face.marks left right
  obtain ⟨haNo, haSites, haMarks, haFresh, haSize, haTime⟩ := collectIndexedTiedFace_verified y stamp leftEligible
    cursors contacts marks left hCursorSize hMarkSize hFresh L.startValid L.connected
  obtain ⟨haRowsSize, haRows⟩ := collectIndexedTiedFace_cache y stamp leftEligible cursors contacts marks left hCursorSize hContactSize
  obtain ⟨hbNo, hbSites, hbMarks, hbFresh, hbSize, hbTime⟩ := collectIndexedTiedFace_verified y (stamp + 1) rightEligible
    first.out.cursors first.out.contacts first.out.face.marks right haSize haMarks haFresh R.startValid R.connected
  obtain ⟨hbRowsSize, hbRows⟩ := collectIndexedTiedFace_cache y (stamp + 1) rightEligible first.out.cursors first.out.contacts
    first.out.face.marks right haSize haRowsSize
  have hLCache (i : Fin n) (hi : leftEligible i = true) : cached i = boundaryContactRow cursors y leftEligible i := by
    have hAbsent : i ∉ second.out.face.covered := fun h => hDisjoint i hi ((hbSites i).mp h)
    have hSecond := hbRows i
    change cached i = if i ∈ second.out.face.covered then _ else first.out.contacts.getD i.val [] at hSecond
    rw [hSecond, ite_eq_right hAbsent]
    exact (haRows i).trans (ite_eq_left ((haSites i).mpr hi))
  have hRCache (i : Fin n) (hi : rightEligible i = true) : cached i = boundaryContactRow first.out.cursors y rightEligible i :=
    (hbRows i).trans (ite_eq_left ((hbSites i).mpr hi))
  let LC := L.withRows cached hLCache
  let RC := R.withRows cached hRCache
  obtain ⟨hSome, hValid, hTime, hSize, hFinal⟩ := prepareBridgeEvent_verified lift hX (stamp + 2)
    isLeft leftEligible rightEligible cached second.out.face.marks left right hbMarks hbFresh LC RC hSep hSide
  have hASet : first.out.face.covered.toFinset = L.face := by
    ext i
    exact List.mem_toFinset.trans ((haSites i).trans (L.sites i))
  have hBSet : second.out.face.covered.toFinset = R.face := by
    ext i
    exact List.mem_toFinset.trans ((hbSites i).trans (R.sites i))
  have hALen : first.out.face.covered.length = L.face.card := by rw [← List.toFinset_card_of_nodup haNo, hASet]
  have hBLen : second.out.face.covered.length = R.face.card := by rw [← List.toFinset_card_of_nodup hbNo, hBSet]
  change first.steps + 12 * indexedBoundaryWork n first.out.cursors ≤
    12 * indexedBoundaryWork n cursors + 284 * first.out.face.covered.length + 16 at haTime
  change second.steps + 12 * indexedBoundaryWork n second.out.cursors ≤
    12 * indexedBoundaryWork n first.out.cursors + 284 * second.out.face.covered.length + 16 at hbTime
  change event.steps ≤ 340 * (L.face.card + R.face.card) + 196 at hTime
  refine ⟨hSome, hValid, hbSize, hbRowsSize, hSize, hFinal, ?_⟩
  change first.steps + second.steps + event.steps + 24 + 12 * indexedBoundaryWork n second.out.cursors ≤ _
  omega

end ConvexLean.AreaEnvelope
