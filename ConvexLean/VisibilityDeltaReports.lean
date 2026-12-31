import ConvexLean.VisibilityParentJournal

/-! Walk the boundary sources once, reading each one-hop row from a sparse parent journal. -/

noncomputable section

namespace ConvexLean.PolygonVisibility.ParentJournal

open Cost (Counted)

variable {n : ℕ} {P : Input n} {R : Set Point}

def emit (P : Input n) (J : Journal n) (s : Fin n) (e : Stamp n) : Option (Edge n) :=
  if J.current.get e.1 = some (s,e.2) ∧ (P.pt s).1 < (P.pt e.1).1 then some (s,e.1) else none

theorem emit_iff (P : Input n) (J : Journal n) (s : Fin n) (e : Stamp n) (a b : Fin n) :
    emit P J s e = some (a,b) ↔
      s = a ∧ e.1 = b ∧ J.current.get e.1 = some (s,e.2) ∧ (P.pt s).1 < (P.pt e.1).1 := by
  unfold emit
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    rintro ⟨_,_,hCurrent,hOrder⟩
    exact h ⟨hCurrent,hOrder⟩

def scanBucket (P : Input n) (J : Journal n) (s : Fin n) : List (Stamp n) → Counted (List (Edge n))
  | [] => ⟨[],4⟩
  | e :: es =>
    let r := scanBucket P J s es
    ⟨match emit P J s e with | none => r.out | some a => a :: r.out,r.steps+20⟩

theorem scanBucket_out (P : Input n) (J : Journal n) (s : Fin n) (es : List (Stamp n)) :
    (scanBucket P J s es).out = es.filterMap (emit P J s) := by
  induction es with
  | nil => rfl
  | cons e es ih => cases he : emit P J s e <;> simp [scanBucket,he,ih]

theorem scanBucket_steps (P : Input n) (J : Journal n) (s : Fin n) (es : List (Stamp n)) :
    (scanBucket P J s es).steps = 20*es.length+4 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [scanBucket,List.length_cons,ih]; omega

def scan (P : Input n) (J : Journal n) (s : Fin n) : Counted (List (Edge n)) :=
  scanBucket P J s (J.buckets.get s)

theorem scan_size (P : Input n) (J : Journal n) (s : Fin n) :
    (scan P J s).out.length ≤ (J.buckets.get s).length := by
  rw [scan,scanBucket_out]
  exact List.length_filterMap_le _ _

theorem scan_mem (P : Input n) {J : Journal n} (hJ : J.Valid) (s a b : Fin n) :
    (a,b) ∈ (scan P J s).out ↔ s = a ∧ J.read b = some s ∧ (P.pt s).1 < (P.pt b).1 := by
  rw [scan,scanBucket_out]
  constructor
  · intro h
    obtain ⟨⟨v,k⟩,hv,he⟩ := List.mem_filterMap.mp h
    obtain ⟨rfl,rfl,hNow,hX⟩ := (emit_iff P J s (v,k) a b).mp he
    exact ⟨rfl,by simp [Journal.read,hNow],hX⟩
  · rintro ⟨rfl,hRead,hX⟩
    cases hNow : J.current.get b with
    | none => simp [Journal.read,hNow] at hRead
    | some e =>
      obtain ⟨a,k⟩ := e
      have he : a = s := by simpa [Journal.read,hNow] using hRead
      subst a
      exact List.mem_filterMap.mpr ⟨(b,k),hJ.present b s k hNow,
        (emit_iff P J s (b,k) s b).mpr ⟨rfl,rfl,hNow,hX⟩⟩

theorem scan_nodup (P : Input n) {J : Journal n} (hJ : J.Valid) (s : Fin n) : (scan P J s).out.Nodup := by
  rw [scan,scanBucket_out]
  apply List.Nodup.filterMap _ (hJ.bucketNodup s)
  intro e f ⟨a,b⟩ he hf
  have heS : emit P J s e = some (a,b) := by simpa using he
  have hfS : emit P J s f = some (a,b) := by simpa using hf
  obtain ⟨_,heV,heNow,_⟩ := (emit_iff P J s e a b).mp heS
  obtain ⟨_,hfV,hfNow,_⟩ := (emit_iff P J s f a b).mp hfS
  rw [heV] at heNow
  rw [hfV] at hfNow
  have hStamp : (s,e.2) = (s,f.2) := Option.some.inj (heNow.symm.trans hfNow)
  have hTime : e.2 = f.2 := (Prod.mk.inj hStamp).2
  exact Prod.ext (heV.trans hfV.symm) hTime

structure Visit (n : ℕ) where
  source : Fin n
  changes : List (Change n)

def sweep (P : Input n) (J : Journal n) : List (Visit n) → Counted (List (Edge n))
  | [] => ⟨[],4⟩
  | v :: visits =>
    let now := applyChanges J v.changes
    let row := scan P now.out v.source
    let next := sweep P now.out visits
    ⟨row.out++next.out,now.steps+row.steps+next.steps+8*row.out.length+12⟩

def sourceTrace (f : ParentMap n) : List (Visit n) → List (Fin n × ParentMap n)
  | [] => []
  | v :: visits =>
    let next := expected f v.changes
    (v.source,next) :: sourceTrace next visits

theorem sweep_mem (P : Input n) {J : Journal n} (hJ : J.Valid) (vs : List (Visit n)) (a b : Fin n) :
    (a,b) ∈ (sweep P J vs).out ↔
      ∃ f, (a,f) ∈ sourceTrace J.read vs ∧ f b = some a ∧ (P.pt a).1 < (P.pt b).1 := by
  induction vs generalizing J with
  | nil => simp [sweep,sourceTrace]
  | cons v vs ih =>
    let now := (applyChanges J v.changes).out
    have hNow := applyChanges_valid hJ v.changes
    have hRow := scan_mem P hNow v.source a b
    have hTail := ih hNow
    rw [applyChanges_read] at hRow hTail
    simp only [sweep,List.mem_append,sourceTrace,List.mem_cons]
    rw [hRow,hTail]
    constructor
    · rintro (⟨rfl,h,hX⟩ | ⟨f,hf,h,hX⟩)
      · exact ⟨_,Or.inl rfl,h,hX⟩
      · exact ⟨f,Or.inr hf,h,hX⟩
    · rintro ⟨f,h | h,hp,hX⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact Or.inl ⟨rfl,hp,hX⟩
      · exact Or.inr ⟨f,h,hp,hX⟩

theorem sourceTrace_sources (f : ParentMap n) (vs : List (Visit n)) :
    (sourceTrace f vs).map Prod.fst = vs.map Visit.source := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih => simp [sourceTrace,ih]

theorem sweep_nodup (P : Input n) {J : Journal n} (hJ : J.Valid) (vs : List (Visit n))
    (hRoots : (vs.map Visit.source).Nodup) : (sweep P J vs).out.Nodup := by
  induction vs generalizing J with
  | nil => simp [sweep]
  | cons v vs ih =>
    obtain ⟨hHead,hTail⟩ := List.nodup_cons.mp hRoots
    have hNow := applyChanges_valid hJ v.changes
    apply (scan_nodup P hNow v.source).append (ih hNow hTail)
    rintro ⟨a,b⟩ ha hb
    have he := ((scan_mem P hNow v.source a b).mp ha).1
    obtain ⟨f,hf,_,_⟩ := (sweep_mem P hNow vs a b).mp hb
    have hMem := List.mem_map_of_mem (f := Prod.fst) hf
    rw [sourceTrace_sources,← he] at hMem
    exact hHead hMem

def editMass (vs : List (Visit n)) : ℕ := (vs.map fun v => v.changes.length).sum

theorem sweep_steps (P : Input n) (J : Journal n) (vs : List (Visit n))
    (hRoots : (vs.map Visit.source).Nodup) :
    (sweep P J vs).steps ≤ 32*(J.mass (vs.map Visit.source)+2*editMass vs+vs.length+1) := by
  induction vs generalizing J with
  | nil => simp [sweep,Journal.mass,editMass]
  | cons v vs ih =>
    let now := (applyChanges J v.changes).out
    have hMass := applyChanges_mass J v.changes ((v :: vs).map Visit.source) hRoots
    have hRest := ih now (List.nodup_cons.mp hRoots).2
    have hRow := scan_size P now v.source
    have hRowSteps : (scan P now v.source).steps = 20*(now.buckets.get v.source).length+4 := scanBucket_steps ..
    have hUp := applyChanges_steps J v.changes
    change (now.buckets.get v.source).length+now.mass (vs.map Visit.source) ≤
      (J.buckets.get v.source).length+J.mass (vs.map Visit.source)+v.changes.length at hMass
    change (applyChanges J v.changes).steps+(scan P now v.source).steps+(sweep P now vs).steps+
      8*(scan P now v.source).out.length+12 ≤
        32*((J.buckets.get v.source).length+J.mass (vs.map Visit.source)+
          2*(v.changes.length+editMass vs)+(vs.length+1)+1)
    omega

structure Plan (n : ℕ) where
  first : List (Change n)
  visits : List (Visit n)
  distinctSources : (visits.map Visit.source).Nodup
  allSources : ∀ p, p ∈ visits.map Visit.source

def Plan.totalEdits (T : Plan n) : ℕ := T.first.length+editMass T.visits

def Plan.trees (T : Plan n) : List (Fin n × ParentMap n) :=
  sourceTrace (expected (empty n).read T.first) T.visits

structure Plan.Certified (T : Plan n) (P : Input n) (R : Set Point) : Prop where
  oneHop : ∀ s f, (s,f) ∈ T.trees → ∀ v, (P.pt s).1 < (P.pt v).1 →
    (f v = some s ↔ Sees R (P.pt s) (P.pt v))

def run (P : Input n) (T : Plan n) : Counted (List (Edge n)) :=
  let first := applyChanges (empty n) T.first
  let r := sweep P first.out T.visits
  ⟨r.out,first.steps+r.steps+12*n+8⟩

theorem run_mem (T : Plan n) (h : T.Certified P R) (a b : Fin n) :
    (a,b) ∈ (run P T).out ↔ (P.pt a).1 < (P.pt b).1 ∧ Sees R (P.pt a) (P.pt b) := by
  change (a,b) ∈ (sweep P (applyChanges (empty n) T.first).out T.visits).out ↔ _
  rw [sweep_mem P (applyChanges_valid (empty_valid n) T.first),applyChanges_read]
  change (∃ f, (a,f) ∈ T.trees ∧ f b = some a ∧ (P.pt a).1 < (P.pt b).1) ↔ _
  constructor
  · rintro ⟨f,hf,hB,hX⟩
    exact ⟨hX,(h.oneHop a f hf b hX).mp hB⟩
  · rintro ⟨hX,hSee⟩
    have hs : a ∈ T.trees.map Prod.fst := by
      rw [Plan.trees,sourceTrace_sources]
      exact T.allSources a
    obtain ⟨⟨s,f⟩,hf,he⟩ := List.mem_map.mp hs
    change s = a at he
    subst a
    exact ⟨f,hf,(h.oneHop s f hf b hX).mpr hSee,hX⟩

theorem run_nodup (P : Input n) (T : Plan n) : (run P T).out.Nodup :=
  sweep_nodup P (applyChanges_valid (empty_valid n) T.first) T.visits T.distinctSources

theorem run_steps (P : Input n) (T : Plan n) : (run P T).steps ≤ 64*(n+T.totalEdits+1) := by
  let first := applyChanges (empty n) T.first
  have hN : T.visits.length ≤ n := by
    have hCard := (T.visits.map Visit.source).toFinset.card_le_univ
    rwa [List.toFinset_card_of_nodup T.distinctSources,List.length_map,Fintype.card_fin] at hCard
  have hEmpty : (empty n).mass (T.visits.map Visit.source) = 0 := by
    simp [Journal.mass,empty,Vector.get,List.map_const',Function.comp_def]
  have hMass := applyChanges_mass (empty n) T.first _ T.distinctSources
  rw [hEmpty,zero_add] at hMass
  have hSweep := sweep_steps P first.out T.visits T.distinctSources
  have hFirst := applyChanges_steps (empty n) T.first
  change first.steps = 24*T.first.length+4 at hFirst
  change first.out.mass (T.visits.map Visit.source) ≤ T.first.length at hMass
  change first.steps+(sweep P first.out T.visits).steps+12*n+8 ≤ 64*(n+(T.first.length+editMass T.visits)+1)
  omega

def reports (T : Plan n) (h : T.Certified P R) : Counted (FanPrepare.Reports P R) :=
  let r := run P T
  ⟨⟨r.out,run_nodup P T,fun e he => ((run_mem T h e.1 e.2).mp he).1,
    fun e he => ((run_mem T h e.1 e.2).mp he).2⟩,r.steps⟩

theorem reports_complete (T : Plan n) (h : T.Certified P R) : (reports T h).out.Complete :=
  fun {a b} hx hv => (run_mem T h a b).mpr ⟨hx,hv⟩

theorem reports_steps (T : Plan n) (h : T.Certified P R) :
    (reports T h).steps ≤ 64*(n+T.totalEdits+1) := run_steps P T

def visibleEdges (P : Input n) (R : Set Point) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter fun e => (P.pt e.1).1 < (P.pt e.2).1 ∧ Sees R (P.pt e.1) (P.pt e.2)

theorem reports_exact_edge_count (T : Plan n) (h : T.Certified P R) :
    (reports T h).out.edges.length = (visibleEdges P R).card := by
  have hE : (run P T).out.toFinset = visibleEdges P R := by
    ext ⟨a,b⟩
    simp [visibleEdges,run_mem T h a b]
  change (run P T).out.length = _
  rw [← List.toFinset_card_of_nodup (run_nodup P T),hE]

def reportsFrom (T : Counted (Plan n)) (h : T.out.Certified P R) : Counted (FanPrepare.Reports P R) :=
  let r := reports T.out h
  ⟨r.out,T.steps+r.steps⟩

theorem reportsFrom_verified (T : Counted (Plan n)) (h : T.out.Certified P R)
    (setupFactor editFactor : ℕ)
    (hSetup : T.steps ≤ setupFactor*(n+(visibleEdges P R).card+1))
    (hEdits : T.out.totalEdits ≤ editFactor*(n+(visibleEdges P R).card+1)) :
    (reportsFrom T h).out.Complete ∧ (reportsFrom T h).steps ≤
      (setupFactor+64*(editFactor+1))*(n+(visibleEdges P R).card+1) := by
  let k := n+(visibleEdges P R).card+1
  have hR := reports_steps T.out h
  have hS : n+T.out.totalEdits+1 ≤ (editFactor+1)*k := by
    rw [Nat.add_mul,one_mul]
    dsimp [k]
    omega
  refine ⟨reports_complete T.out h,?_⟩
  have hB := hR.trans (Nat.mul_le_mul_left 64 hS)
  change T.steps+(reports T.out h).steps ≤ (setupFactor+64*(editFactor+1))*k
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add hSetup hB

end ConvexLean.PolygonVisibility.ParentJournal
