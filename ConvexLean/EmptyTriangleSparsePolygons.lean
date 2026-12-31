import ConvexLean.EmptyTriangleSparseSizes
import ConvexLean.EmptyTriangleSparseLayerGeometry

/-! The sparse array totals count distinct words of the designated length. -/
namespace ConvexLean.EmptyTriangleSparseLayer

open EmptyTriangleQueues
open EmptyTriangleQueueGeometry
open RaySearch (Terrain)

variable {n : Nat}

private theorem edge_head {T : Terrain (Fin n)} {turn : Turn n} {a b : Fin n} {rest : List (Fin n)}
    (h : LeftTurnWalk T turn (a::b::rest)) : T.Visible a b := by
  cases rest with
  | nil => exact h
  | cons c rest => exact h.1

theorem mem_tails (T : Terrain (Fin n)) (turn : Turn n)
    (hTurn : ∀ a b c, turn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c))
    (k : Nat) {a b : Fin n} (hab : T.Visible a b) (path : List (Fin n)) :
    path ∈ tails (report turn).out turn k a b ↔ path.length = k ∧ LeftTurnWalk T turn (a::b::path) := by
  have hReport := report_terrain_exact T turn hTurn
  induction k generalizing a b path with
  | zero =>
    cases path with
    | nil => simp [tails,LeftTurnWalk,hab]
    | cons c rest => simp [tails]
  | succ k ih =>
    cases path with
    | nil => simp [tails,List.mem_flatMap,List.mem_map]
    | cons c rest =>
      simp only [tails,List.mem_flatMap,List.mem_filter,List.mem_map]
      constructor
      · rintro ⟨e,⟨hOut,hAccept⟩,path,hPath,hCons⟩
        obtain ⟨hC,rfl⟩ := List.cons.inj hCons
        have hBC := (hReport b e.1).mp (outgoing_edge_mem turn (id := e.2) (by simpa using hOut))
        obtain ⟨hlen,hWalk⟩ := (ih hBC path).mp hPath
        have hLeft : turn a b e.1 = true := by
          simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at hAccept
          exact hAccept.2
        simp only [← hC,List.length_cons,hlen]
        exact ⟨True.intro,hab,hLeft,hWalk⟩
      · rintro ⟨hLen,hWalk⟩
        have hBC := edge_head hWalk.2.2
        obtain ⟨id,hStamp⟩ := stamp_exists ((hReport b c).mpr hBC)
        have hOut := (outgoing_id_iff turn b c id).mpr hStamp
        have hAccept : accepts turn b (a,0) (c,id) = true := by
          simp only [accepts,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨hBC.1,hWalk.2.1⟩
        have hRest : rest.length = k := Nat.succ.inj hLen
        exact ⟨(c,id),⟨hOut,hAccept⟩,rest,(ih hBC rest).mpr ⟨hRest,hWalk.2.2⟩,rfl⟩

theorem tails_nodup (turn : Turn n) (k : Nat) (a b : Fin n) :
    (tails (report turn).out turn k a b).Nodup := by
  induction k generalizing a b with
  | zero => simp [tails]
  | succ k ih =>
    rw [tails,List.nodup_flatMap]
    refine ⟨fun e _ => (ih b e.1).map (fun _ _ he => (List.cons.inj he).2), ?_⟩
    have hRank : (((report turn).out.outgoing.get b).filter (accepts turn b (a,0))).Pairwise
        (fun e f => e.1 > f.1) :=
      (List.pairwise_map.mp (report_outgoing_reverse_order turn b)).sublist List.filter_sublist
    apply hRank.imp
    intro e f hLt w hw he
    obtain ⟨_,_,h1⟩ := List.mem_map.mp hw
    obtain ⟨_,_,h2⟩ := List.mem_map.mp he
    exact hLt.ne (List.cons.inj (h2.trans h1.symm)).1

private def wordsFrom (s : State n) (continuations : Fin n → Fin n → List (List (Fin n))) : List (List (Fin n)) :=
  (List.finRange n).flatMap fun b => (s.incoming.get b).flatMap fun e =>
    (continuations e.1 b).map (fun w => e.1::b::w)

def polygonWords (s : State n) (turn : Turn n) (k : Nat) : List (List (Fin n)) :=
  wordsFrom s (tails s turn k)

theorem reported_sized_words (turn : Turn n) (h : OrderedTests (report turn).out turn) (k d : Nat) (hd : d ≤ k) :
    ((sized (report turn).out turn k).out.totals[k-d]?.getD 0) = (polygonWords (report turn).out turn d).length := by
  rw [reported_sized_total turn h k d hd]
  simp [polygonWords,wordsFrom,List.length_flatMap]

theorem mem_polygonWords (T : Terrain (Fin n)) (turn : Turn n)
    (hTurn : ∀ a b c, turn a b c = true ↔ 0 < orient (T.pt a) (T.pt b) (T.pt c))
    (k : Nat) (word : List (Fin n)) :
    word ∈ polygonWords (report turn).out turn k ↔ word.length = k+2 ∧ LeftTurnWalk T turn word := by
  have hReport := report_terrain_exact T turn hTurn
  simp only [polygonWords,wordsFrom,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · rintro ⟨b,e,he,path,hPath,rfl⟩
    have hab := (hReport e.1 b).mp (incoming_edge_mem turn (id := e.2) (by simpa using he))
    obtain ⟨hlen,hWalk⟩ := (mem_tails T turn hTurn k hab path).mp hPath
    exact ⟨by simp [hlen], hWalk⟩
  · rintro ⟨hLen,hWalk⟩
    cases word with
    | nil => simp at hLen
    | cons a rest =>
      cases rest with
      | nil => simp at hLen
      | cons b path =>
        have hab := edge_head hWalk
        obtain ⟨id,hStamp⟩ := stamp_exists ((hReport a b).mpr hab)
        have hInc := (incoming_id_iff turn a b id).mpr hStamp
        have hPath : path.length = k := by simpa using hLen
        exact ⟨b,(a,id),hInc,path,(mem_tails T turn hTurn k hab path).mpr ⟨hPath,hWalk⟩,rfl⟩

private theorem wordsFrom_nodup {visible : Fin n → Fin n → Prop} {turn : Turn n}
    (rules : EmptyTriangleLatestNeighbors.Rules visible turn)
    (continuations : Fin n → Fin n → List (List (Fin n))) (h : ∀ a b, (continuations a b).Nodup) :
    (wordsFrom (report turn).out continuations).Nodup := by
  rw [wordsFrom,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro b _
    rw [List.nodup_flatMap]
    refine ⟨fun e _ => (h e.1 b).map (fun _ _ he => (List.cons.inj (List.cons.inj he).2).2),?_⟩
    apply (List.pairwise_map.mp (report_incoming_reverse_order rules b)).imp
    intro e f hLt word hw he
    obtain ⟨_,_,h1⟩ := List.mem_map.mp hw
    obtain ⟨_,_,h2⟩ := List.mem_map.mp he
    exact hLt.ne (List.cons.inj (h2.trans h1.symm)).1
  · apply (List.nodup_finRange n).imp
    intro b c hNe word hw he
    obtain ⟨_,_,hB⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,_,hC⟩ := List.mem_flatMap.mp he
    obtain ⟨_,_,h1⟩ := List.mem_map.mp hB
    obtain ⟨_,_,h2⟩ := List.mem_map.mp hC
    exact hNe (List.cons.inj (List.cons.inj (h1.trans h2.symm)).2).1

theorem polygonWords_nodup {visible : Fin n → Fin n → Prop} {turn : Turn n}
    (rules : EmptyTriangleLatestNeighbors.Rules visible turn) (k : Nat) :
    (polygonWords (report turn).out turn k).Nodup :=
  wordsFrom_nodup rules _ (tails_nodup turn k)

theorem allTails_mem_iff_tails (s : State n) (turn : Turn n) (a b : Fin n) (path : List (Fin n)) :
    path ∈ allTails s turn a b ↔ path ∈ tails s turn path.length a b := by
  induction path generalizing a b with
  | nil => rw [allTails]; simp [tails]
  | cons c rest ih =>
    rw [allTails]
    simp only [List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_attach,true_and,
      List.mem_map,List.length_cons,tails]
    constructor
    · rintro ⟨e,x,hx,he⟩
      have hRest := (List.cons.inj he).2
      subst x
      exact ⟨e.val,e.property,rest,(ih b e.val.1).mp hx,he⟩
    · rintro ⟨e,he,x,hx,hEq⟩
      have hRest := (List.cons.inj hEq).2
      subst x
      exact ⟨⟨e,he⟩,rest,(ih b e.1).mpr hx,hEq⟩

theorem allTails_nodup (turn : Turn n) (a b : Fin n) : (allTails (report turn).out turn a b).Nodup := by
  rw [allTails,List.nodup_cons]
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,hne⟩ := List.mem_map.mp he
    exact List.cons_ne_nil _ _ hne
  · rw [List.nodup_flatMap]
    refine ⟨?_,?_⟩
    · intro e _
      exact (allTails_nodup turn b e.val.1).map (fun _ _ he => (List.cons.inj he).2)
    · let f := ((report turn).out.outgoing.get b).filter (accepts turn b (a,0))
      have hRank : f.Pairwise (fun e e' => e.1 > e'.1) :=
        (List.pairwise_map.mp (report_outgoing_reverse_order turn b)).sublist List.filter_sublist
      have hAttached : f.attach.Pairwise (fun e e' => e.val.1 > e'.val.1) := by
        have hMap : (f.attach.map Subtype.val) = f := by
          simpa only [id_eq,List.map_id] using List.attach_map_val (l := f) (f := id)
        have hMapped : (f.attach.map Subtype.val).Pairwise (fun e e' => e.1 > e'.1) := hMap.symm ▸ hRank
        rwa [List.pairwise_map] at hMapped
      apply hAttached.imp
      intro e e' hLt word hw he
      obtain ⟨_,_,h1⟩ := List.mem_map.mp hw
      obtain ⟨_,_,h2⟩ := List.mem_map.mp he
      exact hLt.ne (List.cons.inj (h2.trans h1.symm)).1
termination_by n-b.val
decreasing_by
  have h := (List.mem_filter.mp e.property).2
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have _hLt : b.val < e.val.1.val := h.1
  have _hUpper := e.val.1.isLt
  omega

def allPolygonWords (s : State n) (turn : Turn n) : List (List (Fin n)) :=
  wordsFrom s (allTails s turn)

private theorem tails_length_of_mem {s : State n} {turn : Turn n} {k : Nat} {a b : Fin n}
    {path : List (Fin n)} (hPath : path ∈ tails s turn k a b) : path.length = k := by
  induction k generalizing a b path with
  | zero => simpa [tails] using congrArg List.length (show path = [] by simpa [tails] using hPath)
  | succ k ih =>
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hPath
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    exact congrArg Nat.succ (ih hw)

theorem mem_allPolygonWords (s : State n) (turn : Turn n) (word : List (Fin n)) :
    word ∈ allPolygonWords s turn ↔ ∃ k, word ∈ polygonWords s turn k := by
  simp only [polygonWords,allPolygonWords,wordsFrom,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · rintro ⟨b,e,he,path,hPath,rfl⟩
    exact ⟨path.length,b,e,he,path,(allTails_mem_iff_tails s turn e.1 b path).mp hPath,rfl⟩
  · rintro ⟨k,b,e,he,path,hPath,rfl⟩
    have hLen := tails_length_of_mem hPath
    exact ⟨b,e,he,path,(allTails_mem_iff_tails s turn e.1 b path).mpr (hLen.symm ▸ hPath),rfl⟩

theorem allPolygonWords_nodup {visible : Fin n → Fin n → Prop} {turn : Turn n}
    (rules : EmptyTriangleLatestNeighbors.Rules visible turn) : (allPolygonWords (report turn).out turn).Nodup :=
  wordsFrom_nodup rules _ (allTails_nodup turn)

theorem reported_total_polygonWords (turn : Turn n) (h : OrderedTests (report turn).out turn) :
    (total (report turn).out turn).out = (allPolygonWords (report turn).out turn).length := by
  rw [reported_total_words turn h]
  simp [allPolygonWords,wordsFrom,List.length_flatMap]

end ConvexLean.EmptyTriangleSparseLayer
