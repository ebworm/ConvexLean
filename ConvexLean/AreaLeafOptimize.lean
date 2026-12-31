import ConvexLean.AreaPreparedLeaf

/-! Decode the numeric prefix maximum at a prepared leaf and verify it
against the eligible arriving path histories. -/

noncomputable section

namespace ConvexLean.AreaRecurrence

open AreaBuckets (Write)
open AreaEnvelope (write value value_write)
open CutSchedule.SparseCutRuns (AtVertex)
open CutSchedule.SparseLiveAssembly (Prepared)
open CutSchedule.SparsePortOffsets (address)

variable {n H : Nat}

def leafSeed : Write := ⟨0, 0, 0, 0, write (0, 0) 0⟩

private theorem leafSeed_decode (scores : Scores n) (v : Fin n) :
    decodeLocal scores v leafSeed = some (Prefix.initial v) := rfl

private theorem leafSeed_value : value (0, 0) leafSeed.lift = 0 := by simp [leafSeed, value_write, PolygonArea.det]

theorem encodeLocal_spec (prep : Prepared H) (scores : Scores n) (p : AtVertex H)
    (v : Fin n) (w : Write) (h : encodeLocal prep scores p = some w) :
    ∃ candidate, getPort prep scores p.port = some candidate ∧
      decodeLocal scores v w = some candidate ∧ value (0, 0) w.lift = candidate.score := by
  cases hAddr : address prep.offsets p.port with
  | none => simp [encodeLocal, hAddr] at h
  | some a =>
    simp only [encodeLocal, hAddr] at h
    change (scores.getD a none).bind (fun v => some (⟨a + 1, 0, 0, 0, write (0, 0) v.score⟩ : Write)) = some w at h
    cases hRead : scores.getD a none with
    | none => simp only [hRead, Option.bind_none, reduceCtorEq] at h
    | some candidate =>
      have he : (⟨a + 1, 0, 0, 0, write (0, 0) candidate.score⟩ : Write) = w := by
        simpa only [hRead, Option.bind_some, Option.some.injEq] using h
      subst w
      refine ⟨candidate, by simpa only [getPort, hAddr, Option.bind_some] using hRead, ?_, ?_⟩
      · simpa only [decodeLocal, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using hRead
      · simp [value_write, PolygonArea.det]

theorem encodeLocal_exists (prep : Prepared H) (scores : Scores n) (p : AtVertex H)
    (candidate : Prefix (Fin n)) (h : getPort prep scores p.port = some candidate) : ∃ w, encodeLocal prep scores p = some w := by
  cases hAddr : address prep.offsets p.port with
  | none => simp [getPort, hAddr] at h
  | some a =>
    have hRead : scores.getD a none = some candidate := by simpa [getPort, hAddr] using h
    exact ⟨⟨a + 1, 0, 0, 0, write (0, 0) candidate.score⟩, by
      simp only [encodeLocal, hAddr]
      change (scores.getD a none).bind (fun v => some (⟨a + 1, 0, 0, 0, write (0, 0) v.score⟩ : Write)) = _
      simp only [hRead, Option.bind_some]⟩

theorem decodeLeaf_best (prep : Prepared H) (scores : Scores n) (v : Fin n) (vectors : Fin n → Point)
    (start : Bool) (compatible : AtVertex H → Prop) (incoming : AtVertex H → List (Fin n) → Prop)
    (hStates : ∀ p, compatible p → Best vectors v (incoming p) (getPort prep scores p.port))
    (chosen : Option Write)
    (hChoice : AreaBuckets.Best (0, 0) (fun w => (start = true ∧ w = leafSeed) ∨
      ∃ p, compatible p ∧ encodeLocal prep scores p = some w) chosen) :
    Best vectors v (fun vs => (start = true ∧ vs = [v]) ∨ ∃ p, compatible p ∧ incoming p vs)
      (chosen.bind (decodeLocal scores v)) := by
  let writeOK := fun w => (start = true ∧ w = leafSeed) ∨ ∃ p, compatible p ∧ encodeLocal prep scores p = some w
  let historyOK := fun vs => (start = true ∧ vs = [v]) ∨ ∃ p, compatible p ∧ incoming p vs
  have hDecode (w : Write) (hw : writeOK w) : ∃ z, decodeLocal scores v w = some z ∧ z.last = v ∧
      z.Valid vectors ∧ historyOK z.word ∧ value (0, 0) w.lift = z.score := by
    rcases hw with ⟨hStart, rfl⟩ | ⟨p, hp, hCode⟩
    · exact ⟨Prefix.initial v, leafSeed_decode scores v, rfl, Prefix.initial_valid vectors v,
        Or.inl ⟨hStart, rfl⟩, leafSeed_value⟩
    · obtain ⟨z, hz, hDecoded, hValue⟩ := encodeLocal_spec prep scores p v w hCode
      have hState := hStates p hp
      rw [hz] at hState
      exact ⟨z, hDecoded, hState.last, hState.valid, Or.inr ⟨p, hp, hState.admissible⟩, hValue⟩
  have hEncode (vs : List (Fin n)) (hv : historyOK vs) : ∃ w, writeOK w ∧ chainSum vectors vs ≤ value (0, 0) w.lift := by
    rcases hv with ⟨hStart, rfl⟩ | ⟨p, hp, hHistory⟩
    · exact ⟨leafSeed, Or.inl ⟨hStart, rfl⟩, by simp [leafSeed_value, chainSum, PolygonArea.pathDet]⟩
    · have hState := hStates p hp
      cases hGet : getPort prep scores p.port with
      | none => rw [hGet] at hState; exact (hState vs hHistory).elim
      | some z =>
        obtain ⟨w, he⟩ := encodeLocal_exists prep scores p z hGet
        obtain ⟨other, hOther, _, hValue⟩ := encodeLocal_spec prep scores p v w he
        rw [hGet] at hOther hState
        obtain rfl := Option.some.inj hOther
        exact ⟨w, Or.inr ⟨p, hp, he⟩, (hState.maximum vs hHistory).trans_eq hValue.symm⟩
  cases chosen with
  | none =>
    intro vs hv
    obtain ⟨w, hw, _⟩ := hEncode vs hv
    exact hChoice w hw
  | some w =>
    obtain ⟨z, hDecode, hLast, hValid, hAccepted, hValue⟩ := hDecode w hChoice.1
    simp only [Option.bind_some, hDecode]
    refine ⟨hLast, hValid, hAccepted, ?_⟩
    intro vs hv
    obtain ⟨other, hOther, hBound⟩ := hEncode vs hv
    exact (hBound.trans (hChoice.2 other hOther)).trans_eq hValue

end ConvexLean.AreaRecurrence
