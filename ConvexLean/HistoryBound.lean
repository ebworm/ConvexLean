import ConvexLean.WalkSplit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Counting histories in the two-copy sweep of Section 8.4. A fixed start
and the sequence of copy tags and destinations determine the tagged edges. -/

namespace ConvexLean.HistoryBound

variable {C : Type*} {V : Type}

abbrev TaggedEdge (C : Type*) (V : Type) := C × Scan.Edge V

def codeEntry (e : TaggedEdge C V) : C × V := (e.1, e.2.2)

private theorem path_cons {p q : V} {e : Scan.Edge V} {es : List (Scan.Edge V)}
    (h : Scan.Path p q (e :: es)) : e.1 = p ∧ Scan.Path e.2 q es := by
  obtain ⟨m, hFirst, hTail⟩ := Scan.Path.append_iff.mp
    (show Scan.Path p q ([e] ++ es) from h)
  obtain ⟨hm, hEmpty⟩ := Scan.Path.snoc_iff.mp
    (show Scan.Path p m ([] ++ [e]) from hFirst)
  exact ⟨Scan.Path.nil_iff.mp hEmpty, hm ▸ hTail⟩

theorem codeList_injective {start stop₁ stop₂ : V} {as bs : List (TaggedEdge C V)}
    (ha : Scan.Path start stop₁ (as.map Prod.snd))
    (hb : Scan.Path start stop₂ (bs.map Prod.snd))
    (he : as.map codeEntry = bs.map codeEntry) : as = bs := by
  induction as generalizing bs start stop₁ stop₂ with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp at he
  | cons a as ih =>
    cases bs with
    | nil => simp at he
    | cons b bs =>
      obtain ⟨hc, ht⟩ := List.cons.inj he
      obtain ⟨hsa, hta⟩ := path_cons (show Scan.Path start stop₁ (a.2 :: as.map Prod.snd) from ha)
      obtain ⟨hsb, htb⟩ := path_cons (show Scan.Path start stop₂ (b.2 :: bs.map Prod.snd) from hb)
      have hcCopy : a.1 = b.1 := congrArg (fun p : C × V => p.1) hc
      have hcDest : a.2.2 = b.2.2 := congrArg (fun p : C × V => p.2) hc
      have hHead : a = b := Prod.ext hcCopy (Prod.ext (hsa.trans hsb.symm) hcDest)
      subst b
      exact congrArg (List.cons a) (ih hta htb ht)

/-- Bound a family of same-length tagged walks with common start by the
number of fixed-length vectors of copy and destination pairs. -/
theorem card_histories [Fintype C] [Fintype V] {start : V} (length : ℕ)
    (histories : Finset (List (TaggedEdge C V)))
    (hLength : ∀ es ∈ histories, es.length = length)
    (hPath : ∀ es ∈ histories, ∃ stop, Scan.Path start stop (es.map Prod.snd)) :
    histories.card ≤ (Fintype.card C * Fintype.card V) ^ length := by
  classical
  let encode (es : {es // es ∈ histories}) (i : Fin length) : C × V :=
    codeEntry (es.val[i.val]'(by rw [hLength es.val es.property]; exact i.isLt))
  have hInjective : Function.Injective encode := by
    intro a b h
    obtain ⟨u, hu⟩ := hPath a.val a.property
    obtain ⟨v, hv⟩ := hPath b.val b.property
    apply Subtype.ext
    apply codeList_injective hu hv
    apply List.ext_getElem
    · simp [hLength a.val a.property, hLength b.val b.property]
    · intro i ha _
      have hi : i < length := by simpa [hLength a.val a.property] using ha
      simpa [encode] using congrFun h (⟨i, hi⟩ : Fin length)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode hInjective

theorem card_twoCopy_histories {n : ℕ} {start : Fin n} (length : ℕ)
    (histories : Finset (List (TaggedEdge Bool (Fin n))))
    (hLength : ∀ es ∈ histories, es.length = length)
    (hPath : ∀ es ∈ histories, ∃ stop, Scan.Path start stop (es.map Prod.snd)) :
    histories.card ≤ (2 * n) ^ length := by
  simpa using card_histories length histories hLength hPath

end ConvexLean.HistoryBound
