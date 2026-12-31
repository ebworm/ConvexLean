import ConvexLean.SparseCutRuns

/-! Paths in the union of auxiliary cut graphs stay in their originating
    cut. Each edge supplies its actual output and input vertices in that
    union and has a unique connecting path. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts OrderedGraph OfflineTimeTree
open QueryAggregates PathRepresentation

def aux {H : ℕ} (tables : CutIndex H → Arrays) (u v : Port H) : Prop :=
  u.cut = v.cut ∧ Arc (runCut (tables v.cut)).out.store u.id v.id

theorem local_path {H : ℕ} (tables : CutIndex H → Arrays) {i : CutIndex H} {a b : ℕ} {xs : List ℕ}
    (h : Walk (Arc (runCut (tables i)).out.store) a b xs) :
    Walk (aux tables) ⟨i,a⟩ ⟨i,b⟩ (xs.map (Port.mk i)) := by
  induction h with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons ⟨rfl,hArc⟩ ih

theorem global_path {H : ℕ} (tables : CutIndex H → Arrays) {u v : Port H} {xs : List (Port H)}
    (h : Walk (aux tables) u v xs) : u.cut = v.cut ∧
      ∃ ids, Walk (Arc (runCut (tables u.cut)).out.store) u.id v.id ids ∧ xs = ids.map (Port.mk u.cut) := by
  induction h with
  | nil => exact ⟨rfl,[],.nil _,rfl⟩
  | @cons u v w vs hArc hWalk ih =>
    obtain ⟨hUV,hArc⟩ := hArc
    obtain ⟨hVW,rest,hRest,hIDs⟩ := ih
    have ha : Arc (runCut (tables u.cut)).out.store u.id v.id := by simpa only [hUV] using hArc
    have ht : Walk (Arc (runCut (tables u.cut)).out.store) v.id w.id rest := by
      simpa only [hUV] using hRest
    refine ⟨hUV.trans hVW,v.id :: rest,.cons ha ht,?_⟩
    simp only [List.map_cons,hUV]
    exact congrArg₂ List.cons (by cases v; rfl) hIDs

theorem unique_path {H : ℕ} (tables : CutIndex H → Arrays) {i : CutIndex H} {a b : ℕ}
    (h : ∃! xs, Walk (Arc (runCut (tables i)).out.store) a b xs) :
    ∃! path, Walk (aux tables) ⟨i,a⟩ ⟨i,b⟩ path := by
  obtain ⟨xs,hPath,hUnique⟩ := h
  refine ⟨_,local_path tables hPath,?_⟩
  intro path hP
  obtain ⟨_,zs,hZs,rfl⟩ := global_path tables hP
  rw [hUnique zs hZs]

theorem edge_ports {n H : ℕ} {G : OrderedGraph (Fin n)} (F : CutFamily G H) (hPad : n ≤ 2^H)
    (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side) {u v : Fin n} (he : G.edge u v) :
    let lists := (prepare n F.arrays).out.2
    ∃ o ∈ lists.leftPorts.getD u.val [], ∃ a ∈ lists.rightPorts.getD v.val [],
      ∃! path, Walk (aux F.arrays) o.port a.port path := by
  obtain ⟨i,⟨hu,hv⟩,_⟩ := padded_separates_uniquely hPad (G.edge_lt he)
  let A := F.arrays i
  obtain ⟨x,hx,hU⟩ := Offset.left_coord hu
  obtain ⟨y,hy,hV⟩ := Offset.right_coord hv
  have hA : A.side = side i := F.side_eq i
  have hx' : x < A.side := by simpa only [hA] using hx
  have hy' : y < A.side := by simpa only [hA] using hy
  have he' : G.padNat.edge (base i+x) (base i+A.side+y) := by
    have h := (padNat_edge G).mpr he
    simpa only [hU,hV,hA] using h
  obtain ⟨q,hQ⟩ := Option.isSome_iff_exists.mp (Offset.arrival_some (F.models i) hx' hy' he')
  obtain ⟨lo,hi,rfl,hMem,hLo,hHi⟩ := arrival_spec hQ
  obtain ⟨t,out,arr,first,_,_,hWrite,hQuery,hPath⟩ :=
    runCut_edge_record_path (F.models i) (hG i) hx' hy' he' hLo hHi hMem
  let p : AtVertex H := ⟨base i+x,⟨i,out⟩,.write t x first⟩
  let q : AtVertex H := ⟨base i+side i+y,⟨i,arr⟩,.query y lo hi⟩
  exact ⟨p,(prepare_out_mem _ u.isLt).mpr ⟨hU.symm,_,_,_,_,_,hWrite,rfl⟩,
    q,(prepare_in_mem _ v.isLt).mpr ⟨hV.symm,_,_,_,_,_,hQuery,rfl⟩,unique_path F.arrays hPath⟩

end ConvexLean.CutSchedule.SparseCutRuns
