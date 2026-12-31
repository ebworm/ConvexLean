import ConvexLean.SparseCutOrder
import ConvexLean.CutChoiceSweep

/-! Stable live-port filtering preserves schedule order. A compatibility
    test on the stored representatives is sufficient for every edge in
    the corresponding input and output groups. -/

namespace ConvexLean.CutSchedule.SparseCutChoices

open DyadicCuts DyadicCuts.CutOutputOrder SparseCutRuns SparseCutOrder ChoiceSweep

variable {n H : ℕ} {G : OrderedGraph (Fin n)}

def physicalInput {H : ℕ} (p : AtVertex H) : Option (CutIndex H × Option Operation) :=
  some (p.port.cut,some p.op)

def physicalOutput {H : ℕ} (p : AtVertex H) : Option (CutIndex H × WithBot ℕ) :=
  some (p.port.cut,(p.op.position : WithBot ℕ))

def MatchedInput (F : CutFamily G H) (hPad : n ≤ 2^H) (v : Fin n) (p : AtVertex H)
    (x : Fin n) : Prop :=
  G.edge x v ∧ F.inCode hPad v x = physicalInput p

def MatchedOutput (F : CutFamily G H) (hPad : n ≤ 2^H) (v : Fin n) (p : AtVertex H)
    (y : Fin n) : Prop :=
  G.edge v y ∧ F.outCode hPad v y = physicalOutput p

def run (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n)
    (inputs outputs : List (AtVertex H)) : Cost.Counted (List (AtVertex H × ℕ)) :=
  scan (fun p q => test (inRep p) (outRep q)) inputs outputs

theorem orientation (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped) {v : Fin n}
    {test : Fin n → Fin n → Bool} (hTest : ∀ x y, test x y = true ↔ G.edge x y)
    {inRep outRep : AtVertex H → Fin n} {inputs outputs : List (AtVertex H)}
    (hI : ∀ p ∈ inputs, MatchedInput F hPad v p (inRep p))
    (hO : ∀ q ∈ outputs, MatchedOutput F hPad v q (outRep q))
    (hOrdI : inputs.Pairwise fun p q => Earlier (inputKey p) (inputKey q))
    (hOrdO : outputs.Pairwise fun p q => NoLater (outputKey p) (outputKey q)) :
    RowsSuffix (fun p q => test (inRep p) (outRep q)) inputs outputs ∧
      ColumnsPrefix (fun p q => test (inRep p) (outRep q)) inputs outputs := by
  constructor
  · intro p hp
    apply hOrdO.imp_of_mem
    intro a b ha hb hOrd hYes
    have hXv := (hI p hp).1
    obtain ⟨haE, hA⟩ := hO a ha
    obtain ⟨hbE, hB⟩ := hO b hb
    have hXa : G.edge (inRep p) (outRep a) := (hTest _ _).mp hYes
    apply (hTest _ _).mpr
    rcases lt_trichotomy (outRep a) (outRep b) with hLt | he | hGt
    · exact G.row_suffix hX hXv haE hLt hbE hXa
    · exact he ▸ hXa
    · have hRev := outKey_mono F hPad hbE haE hGt.le
      rw [hB,hA] at hRev
      have hEq : outKey (F.outCode hPad v (outRep a)) = outKey (F.outCode hPad v (outRep b)) := by
        rw [hA,hB]
        exact noLater_antisymm hOrd hRev
      exact ((F.portCodes hPad hX).same_column haE hbE ((outKey_eq_iff F hPad haE hbE).mp hEq)
        (inRep p) hXv).mp hXa
  · apply hOrdI.imp_of_mem
    intro a b ha hb hOrd q hq hYes
    have hvw := (hO q hq).1
    obtain ⟨haE,hA⟩ := hI a ha
    obtain ⟨hbE,hB⟩ := hI b hb
    have hab : inRep a < inRep b := by
      by_contra! h
      have hRev := inKey_mono F hPad hbE haE h
      rw [hB,hA] at hRev
      exact hOrd.not_reverse hRev
    exact (hTest _ _).mpr (G.column_prefix hX hab haE hbE hvw ((hTest _ _).mp hYes))

theorem run_spec (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped) {v : Fin n}
    {test : Fin n → Fin n → Bool} (hTest : ∀ x y, test x y = true ↔ G.edge x y)
    {inRep outRep : AtVertex H → Fin n} {inputs outputs : List (AtVertex H)}
    (hI : ∀ p ∈ inputs, MatchedInput F hPad v p (inRep p))
    (hO : ∀ q ∈ outputs, MatchedOutput F hPad v q (outRep q))
    (hOrdI : inputs.Pairwise fun p q => Earlier (inputKey p) (inputKey q))
    (hOrdO : outputs.Pairwise fun p q => NoLater (outputKey p) (outputKey q)) :
    (run test inRep outRep inputs outputs).out.map Prod.fst = inputs ∧
      (∀ r ∈ (run test inRep outRep inputs outputs).out,
        CorrectEntry (fun p q => test (inRep p) (outRep q)) outputs r.1 r.2) ∧
      (run test inRep outRep inputs outputs).steps ≤ 8*outputs.length+20*inputs.length+4 := by
  obtain ⟨hRow,hCol⟩ := orientation F hPad hX hTest hI hO hOrdI hOrdO
  exact scan_spec _ inputs outputs hRow hCol

theorem entry_for_edge (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped)
    {x v y : Fin n} (hx : G.edge x v) (hy : G.edge v y)
    {test : Fin n → Fin n → Bool} (hTest : ∀ a b, test a b = true ↔ G.edge a b)
    {inRep outRep : AtVertex H → Fin n} {outputs : List (AtVertex H)}
    {p q : AtVertex H} {entry index : ℕ}
    (hp : MatchedInput F hPad v p (inRep p))
    (hq : MatchedOutput F hPad v q (outRep q))
    (hCodeP : F.inCode hPad v x = physicalInput p)
    (hCodeQ : F.outCode hPad v y = physicalOutput q)
    (hEntry : CorrectEntry (fun a b => test (inRep a) (outRep b)) outputs p entry)
    (hIndex : outputs[index]? = some q) :
    (∃! path, CliquePrefix.SuffixList.Route outputs.length entry index path) ↔ G.edge x y := by
  have hInput := (F.portCodes hPad hX).same_row hp.1 hx (hp.2.trans hCodeP.symm) (outRep q) hq.1
  have hOutput := (F.portCodes hPad hX).same_column hq.1 hy (hq.2.trans hCodeQ.symm) x hx
  exact (exact_exit hEntry hIndex).trans ((hTest _ _).trans (hInput.trans hOutput))

def runAt (lists : Lists H) (v : Fin n) (keepIn keepOut : AtVertex H → Bool)
    (test : Fin n → Fin n → Bool) (inRep outRep : AtVertex H → Fin n) :
    Cost.Counted (List (AtVertex H × ℕ)) :=
  let is := (lists.rightPorts.getD v.val []).filter keepIn
  let os := (lists.leftPorts.getD v.val []).filter keepOut
  let r := run test inRep outRep is os
  ⟨r.out, 4*(lists.rightPorts.getD v.val []).length+4*(lists.leftPorts.getD v.val []).length+r.steps+4⟩

theorem prepared_spec (F : CutFamily G H) (hPad : n ≤ 2^H) (hX : G.Capped) (v : Fin n)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (keepIn keepOut : AtVertex H → Bool) (test : Fin n → Fin n → Bool)
    (hTest : ∀ x y, test x y = true ↔ G.edge x y) (inRep outRep : AtVertex H → Fin n) :
    let lists := (prepare n F.arrays).out.2
    let rawI := lists.rightPorts.getD v.val []
    let rawO := lists.leftPorts.getD v.val []
    let is := rawI.filter keepIn
    let os := rawO.filter keepOut
    (∀ p ∈ is, MatchedInput F hPad v p (inRep p)) →
    (∀ q ∈ os, MatchedOutput F hPad v q (outRep q)) →
    let r := runAt lists v keepIn keepOut test inRep outRep
    r.out.map Prod.fst = is ∧
      (∀ p ∈ r.out, CorrectEntry (fun a b => test (inRep a) (outRep b)) os p.1 p.2) ∧
      r.steps ≤ 12*rawO.length+24*rawI.length+8 := by
  intro lists rawI rawO is os hI hO r
  have hOrdI : is.Pairwise fun p q => Earlier (inputKey p) (inputKey q) :=
    (prepare_in_order F.arrays F.side_eq hG v.isLt).filter _
  have hOrdO : os.Pairwise fun p q => NoLater (outputKey p) (outputKey q) :=
    (prepare_out_order F.arrays F.side_eq hG v.isLt).filter _
  obtain ⟨hKeys,hEntries,hPrice⟩ := run_spec F hPad hX hTest hI hO hOrdI hOrdO
  have hILen : is.length ≤ rawI.length := List.length_filter_le _ _
  have hOLen : os.length ≤ rawO.length := List.length_filter_le _ _
  refine ⟨hKeys,hEntries,?_⟩
  change 4*rawI.length+4*rawO.length+(run test inRep outRep is os).steps+4 ≤ _
  omega

end ConvexLean.CutSchedule.SparseCutChoices
