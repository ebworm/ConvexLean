import ConvexLean.SparseLanguage
import ConvexLean.SparseConnectionUnique
import ConvexLean.SparsePortsNodup

/-! Instantiate the word proof with the actual auxiliary cut graph. A
    filtered layout supplies its retained ports and compatible entries. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open OrderedGraph DyadicCuts PathRepresentation

def forFamily {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (short : Bool)
    (ports : Lists H) (entry : ℕ → Port H → Option ℕ) : Assembly H :=
  ⟨n,short,(prepare n F.arrays).out.1,ports,entry⟩

structure Layout {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (ports : Lists H) (entry : ℕ → Port H → Option ℕ) : Prop where
  outputs : ∀ v : Fin n, (ports.outputs v.val).Sublist ((prepare n F.arrays).out.2.outputs v.val)
  inputs : ∀ v : Fin n, (ports.inputs v.val).Sublist ((prepare n F.arrays).out.2.inputs v.val)
  kept : ∀ {u v : Fin n}, G.edge u v →
    ∃ o ∈ ports.outputs u.val, ∃ a ∈ ports.inputs v.val, ∃ path, Walk (aux F.arrays) o.port a.port path
  compatible : ∀ {u v w : Fin n} {a b : AtVertex H} {k : ℕ},
    G.edge u v → G.edge v w → a ∈ ports.inputs v.val → (ports.outputs v.val)[k]? = some b →
    F.inCode hPad v u = SparseCutChoices.physicalInput a →
    F.outCode hPad v w = SparseCutChoices.physicalOutput b →
    ((∃ j ≤ k, entry v.val a.port = some j) ↔ G.edge u w)

private theorem to_aux {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (short : Bool)
    (ports : Lists H) (entry : ℕ → Port H → Option ℕ) {a b : Port H} {path : List (Port H)}
    (h : Walk (forFamily F short ports entry).CutArc a b path) : Walk (aux F.arrays) a b path := by
  induction h with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons ((global_arcs F.arrays).mp hArc) ih

private theorem of_aux {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (short : Bool)
    (ports : Lists H) (entry : ℕ → Port H → Option ℕ) {a b : Port H} {path : List (Port H)}
    (h : Walk (aux F.arrays) a b path) : Walk (forFamily F short ports entry).CutArc a b path := by
  induction h with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons ((global_arcs F.arrays).mpr hArc) ih

theorem connection_language {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ} (layout : Layout F hPad ports entry) :
    ConnectionLanguage (forFamily F short ports entry) G := by
  let C := forFamily F short ports entry
  have hO {u v : Fin n} (p : Link C u v) : p.outPort ∈ (prepare n F.arrays).out.2.outputs u.val :=
    (layout.outputs u).subset (List.mem_of_getElem? p.outAt)
  have hI {u v : Fin n} (p : Link C u v) : p.inPort ∈ (prepare n F.arrays).out.2.inputs v.val :=
    (layout.inputs v).subset p.inAt
  have hAux {u v : Fin n} (p : Link C u v) : Walk (aux F.arrays) p.outPort.port p.inPort.port p.route :=
    to_aux F short ports entry p.connected
  refine ⟨?_,?_,?_,?_⟩
  · exact fun p => only_edges F hX hG (hO p) (hI p) (hAux p)
  · intro u v he
    obtain ⟨o,hOut,a,hIn,path,hPath⟩ := layout.kept he
    obtain ⟨k,hK⟩ := List.mem_iff_getElem?.mp hOut
    exact ⟨⟨k,o,a,path,hK,hIn,of_aux F short ports entry hPath⟩⟩
  · intro u v a b
    obtain ⟨hOut,hIn,hRoute⟩ := port_paths_unique F hPad hX hG (hO a) (hI a) (hAux a) (hO b) (hI b) (hAux b)
    have hN : (ports.outputs u.val).Nodup := (prepared_out_nodup F.arrays u.isLt).sublist (layout.outputs u)
    have hk := (List.getElem?_eq_some_iff.mp a.outAt).choose
    have hIndices := hN.eq_of_getElem?_eq hk (a.outAt.trans ((congrArg some hOut).trans b.outAt.symm))
    cases a
    cases b
    simp_all
  · intro u v w a b
    obtain ⟨hE,_,hACode⟩ := only_edges_codes F hPad hX hG (hO a) (hI a) (hAux a)
    obtain ⟨hF,hBCode,_⟩ := only_edges_codes F hPad hX hG (hO b) (hI b) (hAux b)
    exact layout.compatible hE hF a.inAt b.outAt hACode hBCode

theorem family_language {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ} (layout : Layout F hPad ports entry)
    (word : List (Fin n)) :
    let C := forFamily F short ports entry
    (∃ path, Walk C.Arc .source .sink path ∧ C.read path = word.map Fin.val) ↔ Accepts G short word :=
  (forFamily F short ports entry).language hX (connection_language F hPad hX hG short layout) word

theorem family_unambiguous {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hX : G.Capped) (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
    (short : Bool) {ports : Lists H} {entry : ℕ → Port H → Option ℕ} (layout : Layout F hPad ports entry)
    {xs ys : List (Node H)}
    (hx : Walk (forFamily F short ports entry).Arc .source .sink xs)
    (hy : Walk (forFamily F short ports entry).Arc .source .sink ys)
    (he : (forFamily F short ports entry).read xs = (forFamily F short ports entry).read ys) : xs = ys :=
  (forFamily F short ports entry).unambiguous (connection_language F hPad hX hG short layout) hx hy he

end ConvexLean.CutSchedule.SparseCutRuns
