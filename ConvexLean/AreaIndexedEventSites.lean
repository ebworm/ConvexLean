import ConvexLean.AreaIndexedBridgeEvent

/-! The two physical event lists contain the complete tied faces. The
contact cache preserves the live rows collected by the indexed reads. -/

noncomputable section

namespace ConvexLean.AreaEnvelope

private def faceCertificateAtRows {n : Nat} {eligible : Fin n → Bool} {old : Fin n → List (Fin n)}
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
    have hInside := cert.rowSites a ha b hb
    rw [hRows b ((cert.sites b).mpr hInside)]
    exact cert.reverse a ha b hb
  · intro minimum hm hMin v hv hNe
    rw [hRows v ((cert.sites v).mpr hv)]
    exact cert.smaller minimum hm hMin v hv hNe

private theorem prepareBridgeEvent_sites {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (neighbors : Fin n → List (Fin n)) (marks : Array Nat) (left right : Fin n)
    (hSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (L : TiedFaceCertificate leftEligible neighbors left) (R : TiedFaceCertificate rightEligible neighbors right) :
    let e := (prepareBridgeEvent lift hX stamp isLeft leftEligible rightEligible neighbors marks left right).out
    e.leftSites.toFinset = L.face ∧ e.rightSites.toFinset = R.face := by
  let a := prepareOrderedTiedFace stamp leftEligible neighbors marks left
  obtain ⟨hLeftOrd, hLeftSet, _, hLeftMarks, hNext⟩ := prepareOrderedTiedFace_verified stamp
    leftEligible neighbors marks left L.face hSize hFresh L.startValid L.sites L.connected L.rowSites
    L.rowDegree L.rowNodup L.noSelf L.reverse L.smaller
  obtain ⟨_, hRightSet, _, _, _⟩ := prepareOrderedTiedFace_verified (stamp + 1)
    rightEligible neighbors a.out.marks right R.face hLeftMarks hNext R.startValid R.sites R.connected R.rowSites
    R.rowDegree R.rowNodup R.noSelf R.reverse R.smaller
  exact ⟨hLeftSet, hRightSet⟩

theorem prepareIndexedBridgeEvent_sites {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    (y : ℝ) (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (left right : Fin n) (hCursorSize : cursors.size = n) (hContactSize : contacts.size = n)
    (hMarkSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (L : TiedFaceCertificate leftEligible (boundaryContactRow cursors y leftEligible) left)
    (R : TiedFaceCertificate rightEligible
      (boundaryContactRow (collectIndexedTiedFace y stamp leftEligible cursors contacts marks left).out.cursors y rightEligible) right)
    (hDisjoint : ∀ v, leftEligible v = true → rightEligible v ≠ true) :
    let result := prepareIndexedBridgeEvent lift hX y stamp isLeft leftEligible rightEligible cursors contacts marks left right
    result.out.event.leftSites.toFinset = L.face ∧ result.out.event.rightSites.toFinset = R.face := by
  let first := collectIndexedTiedFace y stamp leftEligible cursors contacts marks left
  let second := collectIndexedTiedFace y (stamp + 1) rightEligible first.out.cursors first.out.contacts first.out.face.marks right
  let cached (i : Fin n) := second.out.contacts.getD i.val []
  obtain ⟨_, haSites, haMarks, haFresh, haSize, _⟩ := collectIndexedTiedFace_verified y stamp leftEligible
    cursors contacts marks left hCursorSize hMarkSize hFresh L.startValid L.connected
  obtain ⟨haRowsSize, haRows⟩ := collectIndexedTiedFace_cache y stamp leftEligible cursors contacts marks left hCursorSize hContactSize
  obtain ⟨_, hbSites, hbMarks, hbFresh, _, _⟩ := collectIndexedTiedFace_verified y (stamp + 1) rightEligible
    first.out.cursors first.out.contacts first.out.face.marks right haSize haMarks haFresh R.startValid R.connected
  obtain ⟨_, hbRows⟩ := collectIndexedTiedFace_cache y (stamp + 1) rightEligible first.out.cursors first.out.contacts
    first.out.face.marks right haSize haRowsSize
  have hLCache (i : Fin n) (hi : leftEligible i = true) : cached i = boundaryContactRow cursors y leftEligible i := by
    have hAbsent : i ∉ second.out.face.covered := fun h => hDisjoint i hi ((hbSites i).mp h)
    have hSecond := hbRows i
    change cached i = if i ∈ second.out.face.covered then _ else first.out.contacts.getD i.val [] at hSecond
    rw [hSecond, ite_eq_right hAbsent]
    exact (haRows i).trans (ite_eq_left ((haSites i).mpr hi))
  have hRCache (i : Fin n) (hi : rightEligible i = true) : cached i = boundaryContactRow first.out.cursors y rightEligible i :=
    (hbRows i).trans (ite_eq_left ((hbSites i).mpr hi))
  let LC := faceCertificateAtRows L cached hLCache
  let RC := faceCertificateAtRows R cached hRCache
  exact prepareBridgeEvent_sites lift hX (stamp + 2) isLeft leftEligible rightEligible cached second.out.face.marks left right
    hbMarks hbFresh LC RC

theorem prepareIndexedBridgeEvent_future {n : Nat} (lift : Fin n → Lift) (hX : StrictMono fun v => (lift v).1.1)
    {y later : ℝ} (hTime : y ≤ later) (stamp : Nat) (isLeft leftEligible rightEligible : Fin n → Bool)
    (cursors : Array (BoundaryCursorData (Fin n))) (contacts : Array (List (Fin n)))
    (marks : Array Nat) (left right : Fin n) (hCursorSize : cursors.size = n)
    (hMarkSize : marks.size = n) (hFresh : ∀ v : Fin n, marks.getD v.val 0 < stamp)
    (L : TiedFaceCertificate leftEligible (boundaryContactRow cursors y leftEligible) left)
    (eligible : Fin n → Bool) (i : Fin n) :
    let result := prepareIndexedBridgeEvent lift hX y stamp isLeft leftEligible rightEligible cursors contacts marks left right
    boundaryContactRow result.out.cursors later eligible i = boundaryContactRow cursors later eligible i := by
  let first := collectIndexedTiedFace y stamp leftEligible cursors contacts marks left
  let firstStart : IndexedFaceTraversal n := ⟨cursors, contacts, ⟨marks.setIfInBounds left.val stamp, [left], []⟩⟩
  let secondStart : IndexedFaceTraversal n := ⟨first.out.cursors, first.out.contacts,
    ⟨first.out.face.marks.setIfInBounds right.val (stamp + 1), [right], []⟩⟩
  obtain ⟨_, _, _, _, hSize, _⟩ := collectIndexedTiedFace_verified y stamp leftEligible
    cursors contacts marks left hCursorSize hMarkSize hFresh L.startValid L.connected
  exact (traverseIndexedFace_future hTime (stamp + 1) rightEligible eligible n secondStart hSize i).trans
    (traverseIndexedFace_future hTime stamp leftEligible eligible n firstStart hCursorSize i)

end ConvexLean.AreaEnvelope
