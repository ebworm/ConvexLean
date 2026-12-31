import ConvexLean.RaySearch
import ConvexLean.RayBatch

/-! Rank-indexed subtree tables and their verified left-first descent. -/
noncomputable section
namespace ConvexLean.RayOracle

open RaySearch
variable {V : Type*} [LinearOrder V]

def rank (marks : Finset ℝ) (lam : ℝ) : ℕ :=
  (marks.filter (· ≤ lam)).card

theorem rank_le_card (marks : Finset ℝ) (lam : ℝ) : rank marks lam ≤ marks.card :=
  Finset.card_filter_le _ _

theorem same_rank_same_marks {marks : Finset ℝ} {a b : ℝ} (h : rank marks a = rank marks b) :
    marks.filter (· ≤ a) = marks.filter (· ≤ b) := by
  rcases le_total a b with hab | hba
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2.trans hab⟩
    · exact h.ge
  · symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        (Finset.mem_filter.mp hx).2.trans hba⟩
    · exact h.le

theorem child_rank_eq {marks child : Finset ℝ} (hChild : child ⊆ marks) {a b : ℝ}
    (h : rank marks a = rank marks b) : rank child a = rank child b := by
  have he := same_rank_same_marks h
  unfold rank
  congr 1
  ext i
  by_cases hi : i ∈ child
  · have hm := hChild hi
    have hCompare : i ≤ a ↔ i ≤ b := by
      constructor
      · intro ha
        have hMem : i ∈ marks.filter (· ≤ a) := Finset.mem_filter.mpr ⟨hm, ha⟩
        rw [he] at hMem
        exact (Finset.mem_filter.mp hMem).2
      · intro hb
        have hMem : i ∈ marks.filter (· ≤ b) := Finset.mem_filter.mpr ⟨hm, hb⟩
        rw [← he] at hMem
        exact (Finset.mem_filter.mp hMem).2
    simp [hi, hCompare]
  · simp [hi]

theorem bridge_comparison_eq {marks : Finset ℝ} {beta a b : ℝ} (hBeta : beta ∈ marks)
    (h : rank marks a = rank marks b) : (beta ≤ a ↔ beta ≤ b) := by
  have he := same_rank_same_marks h
  constructor
  · intro ha
    have hMem : beta ∈ marks.filter (· ≤ a) := Finset.mem_filter.mpr ⟨hBeta, ha⟩
    rw [he] at hMem
    exact (Finset.mem_filter.mp hMem).2
  · intro hb
    have hMem : beta ∈ marks.filter (· ≤ b) := Finset.mem_filter.mpr ⟨hBeta, hb⟩
    rw [← he] at hMem
    exact (Finset.mem_filter.mp hMem).2

structure Row (V : Type*) where
  winner : Option V
  leftRank : ℕ
  rightRank : ℕ

inductive Table (V : Type*)
  | empty
  | leaf (v : V)
  | branch (marks : Finset ℝ) (rows : Array (Row V)) (left right : Table V)

def Table.marks : Table V → Finset ℝ
  | .empty | .leaf _ => ∅
  | .branch marks _ _ _ => marks

def Table.vertices : Table V → Finset V
  | .empty => ∅
  | .leaf v => {v}
  | .branch _ _ left right => left.vertices ∪ right.vertices

def Table.depth : Table V → ℕ
  | .empty | .leaf _ => 0
  | .branch _ _ left right => max left.depth right.depth + 1

/-- Retained table storage in fixed-size words, counting the keys, rows
    and node records of both subtrees. -/
def Table.words : Table V → ℕ
  | .empty | .leaf _ => 8
  | .branch marks rows left right =>
    marks.card + 4 * rows.size + 8 + left.words + right.words

def rowAt (rows : Array (Row V)) (i : ℕ) : Row V :=
  rows.getD i ⟨none, 0, 0⟩

def Table.lookup (t : Table V) (i : ℕ) : Option V :=
  match t with
  | .empty => none
  | .leaf v => some v
  | .branch _ rows _ _ => (rowAt rows i).winner

def WinnerSpec (T : Terrain V) (J : Finset V) (lam : ℝ) : Option V → Prop
  | none => J = ∅
  | some v => BlockMaximum T J lam v

def Table.Valid (T : Terrain V) : Table V → Prop
  | .empty | .leaf _ => True
  | .branch marks rows left right =>
    left.Valid T ∧ right.Valid T ∧
    (∀ x ∈ left.vertices, ∀ y ∈ right.vertices, x < y) ∧
    rows.size = marks.card + 1 ∧
    ∀ lam, let row := rowAt rows (rank marks lam)
      WinnerSpec T (left.vertices ∪ right.vertices) lam row.winner ∧
        row.leftRank = rank left.marks lam ∧ row.rightRank = rank right.marks lam

theorem Table.lookup_spec (T : Terrain V) (t : Table V) (h : t.Valid T) (lam : ℝ) :
    WinnerSpec T t.vertices lam (t.lookup (rank t.marks lam)) := by
  cases t with
  | empty => rfl
  | leaf v =>
    refine ⟨Finset.mem_singleton_self v, fun w hw => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hw
    exact le_rfl
  | branch marks rows left right => exact (h.2.2.2.2 lam).1

def BridgeOK (T : Terrain V) (L R : Finset V) : Option ℝ → Prop
  | none => L = ∅ ∨ R = ∅
  | some beta => ∃ l r, BlockMaximum T L beta l ∧ BlockMaximum T R beta r ∧
      intercept beta (T.pt l) = intercept beta (T.pt r)

theorem bridgeOK_exists (T : Terrain V) {L R : Finset V}
    (hSep : ∀ l ∈ L, ∀ r ∈ R, l < r) : ∃ beta, BridgeOK T L R beta := by
  rcases L.eq_empty_or_nonempty with hL | hL
  · exact ⟨none, Or.inl hL⟩
  rcases R.eq_empty_or_nonempty with hR | hR
  · exact ⟨none, Or.inr hR⟩
  obtain ⟨beta, l, r, hl, hr, he⟩ := bridge_exists T hSep hL hR
  exact ⟨some beta, l, r, hl, hr, he⟩

def mergedMarks (left right : Table V) (beta : Option ℝ) : Finset ℝ :=
  left.marks ∪ right.marks ∪ beta.toList.toFinset

def pickWinner (beta : Option ℝ) (lam : ℝ) : Option V → Option V → Option V
  | none, r => r
  | some l, none => some l
  | some l, some r => if beta.getD lam ≤ lam then some l else some r

def rowFor (left right : Table V) (beta : Option ℝ) (lam : ℝ) : Row V :=
  let li := rank left.marks lam
  let ri := rank right.marks lam
  ⟨pickWinner beta lam (left.lookup li) (right.lookup ri), li, ri⟩

theorem pickWinner_spec {T : Terrain V} {L R : Finset V}
    (hSep : ∀ u ∈ L, ∀ v ∈ R, u < v) {beta : Option ℝ} (hBeta : BridgeOK T L R beta)
    {lam : ℝ} {l r : Option V} (hl : WinnerSpec T L lam l) (hr : WinnerSpec T R lam r) :
    WinnerSpec T (L ∪ R) lam (pickWinner beta lam l r) := by
  cases l with
  | none =>
    rw [show L = ∅ from hl, Finset.empty_union]
    exact hr
  | some l =>
    cases r with
    | none =>
      rw [show R = ∅ from hr, Finset.union_empty]
      exact hl
    | some r =>
      change BlockMaximum T L lam l at hl
      change BlockMaximum T R lam r at hr
      cases beta with
      | none =>
        exfalso
        change L = ∅ ∨ R = ∅ at hBeta
        exact hBeta.elim (fun he => by simpa [he] using hl.mem)
          (fun he => by simpa [he] using hr.mem)
      | some beta =>
        obtain ⟨bl, br, hbl, hbr, hTie⟩ := hBeta
        have hWin := bridge_left_wins_iff T hSep hbl hbr hTie hl hr
        by_cases h : beta ≤ lam
        · simp only [pickWinner, Option.getD_some, ite_eq_left h, WinnerSpec]
          refine ⟨Finset.mem_union.mpr (Or.inl hl.mem), fun v hv => ?_⟩
          exact (Finset.mem_union.mp hv).elim (fun hv => hl.max v hv)
            (fun hv => (hr.max v hv).trans (hWin.mpr h))
        · simp only [pickWinner, Option.getD_some, ite_eq_right h, WinnerSpec]
          refine ⟨Finset.mem_union.mpr (Or.inr hr.mem), fun v hv => ?_⟩
          exact (Finset.mem_union.mp hv).elim
            (fun hv => (hl.max v hv).trans (le_of_not_ge (mt hWin.mp h)))
            (fun hv => hr.max v hv)

theorem rowFor_eq_of_rank {left right : Table V} {beta : Option ℝ} {a b : ℝ}
    (h : rank (mergedMarks left right beta) a = rank (mergedMarks left right beta) b) :
    rowFor left right beta a = rowFor left right beta b := by
  have hl := child_rank_eq (child := left.marks)
    (fun _ hi => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hi)))) h
  have hr := child_rank_eq (child := right.marks)
    (fun _ hi => Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hi)))) h
  simp only [rowFor, hl, hr, Row.mk.injEq, and_true]
  cases beta with
  | none =>
    cases left.lookup (rank left.marks b) <;> cases right.lookup (rank right.marks b) <;>
      simp [pickWinner]
  | some beta =>
    have hMem : beta ∈ mergedMarks left right (some beta) := by simp [mergedMarks]
    have he := bridge_comparison_eq hMem h
    cases left.lookup (rank left.marks b) <;> cases right.lookup (rank right.marks b) <;>
      simp [pickWinner, he]

private def rankRepresentative (marks : Finset ℝ) (i : ℕ) : ℝ := by
  classical
  exact if h : ∃ lam, rank marks lam = i then Classical.choose h else 0

private theorem rank_representative (marks : Finset ℝ) (lam : ℝ) :
    rank marks (rankRepresentative marks (rank marks lam)) = rank marks lam := by
  have h : ∃ z, rank marks z = rank marks lam := ⟨lam, rfl⟩
  simpa only [rankRepresentative, dite_eq_left h] using Classical.choose_spec h

/-- Specify all rank rows from the children and the bridge. Only ranks
    attained by a query are used; their chosen representatives give the
    same stored winner and child indices as the query itself. -/
def assemble (left right : Table V) (beta : Option ℝ) : Table V :=
  let marks := mergedMarks left right beta
  .branch marks (Array.ofFn (n := marks.card + 1) (fun i =>
    rowFor left right beta (rankRepresentative marks i))) left right

theorem assemble_mark_card_le (left right : Table V) (beta : Option ℝ) :
    (assemble left right beta).marks.card ≤ left.marks.card + right.marks.card + 1 := by
  have hCard : beta.toList.toFinset.card ≤ 1 := by cases beta <;> simp
  have hl := Finset.card_union_le left.marks right.marks
  have hr := Finset.card_union_le (left.marks ∪ right.marks) beta.toList.toFinset
  change ((left.marks ∪ right.marks) ∪ beta.toList.toFinset).card ≤ _
  omega

theorem assemble_words_le (left right : Table V) (beta : Option ℝ) :
    (assemble left right beta).words ≤
      12 * ((assemble left right beta).marks.card + 1) + left.words + right.words := by
  simp only [assemble, Table.words, Table.marks, Array.size_ofFn]
  omega

theorem assemble_valid (T : Terrain V) (left right : Table V) (beta : Option ℝ)
    (hl : left.Valid T) (hr : right.Valid T)
    (hSep : ∀ u ∈ left.vertices, ∀ v ∈ right.vertices, u < v)
    (hBeta : BridgeOK T left.vertices right.vertices beta) : (assemble left right beta).Valid T := by
  let marks := mergedMarks left right beta
  let rows := Array.ofFn (n := marks.card + 1)
    (fun i => rowFor left right beta (rankRepresentative marks i))
  change (Table.branch marks rows left right).Valid T
  refine ⟨hl, hr, hSep, Array.size_ofFn, fun lam => ?_⟩
  have hBound : rank marks lam < marks.card + 1 := Nat.lt_succ_of_le (rank_le_card marks lam)
  have hRow : rowAt rows (rank marks lam) = rowFor left right beta lam := by
    simp only [rowAt, rows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hBound,
      Option.getD_some]
    exact rowFor_eq_of_rank (rank_representative marks lam)
  rw [hRow]
  exact ⟨pickWinner_spec hSep hBeta (left.lookup_spec T hl lam) (right.lookup_spec T hr lam), rfl, rfl⟩

private def leftTest (T : Terrain V) (r : Ray) (o : Option V) : Bool :=
  o.any (fun v => decide (r.slope * (T.pt v).1 + r.offset < (T.pt v).2))

private theorem leftTest_iff {T : Terrain V} {r : Ray} {J : Finset V} {o : Option V}
    (h : WinnerSpec T J r.slope o) :
    leftTest T r o = true ↔ ∃ v ∈ J, r.Hits (T.pt v) := by
  cases o with
  | none =>
    change J = ∅ at h
    simp [leftTest, h]
  | some v =>
    rw [block_hits_iff_maximum T r h]
    have he : r.Hits (T.pt v) ↔ r.offset < intercept r.slope (T.pt v) := by
      unfold Ray.Hits intercept
      constructor <;> intro hh <;> linarith only [hh]
    simpa [leftTest, Ray.Hits] using he

structure SearchResult (V : Type*) where
  answer : Option V
  visits : ℕ

/-- After locating the root rank, each level reads one row and tests the
    left child's stored maximizing vertex. -/
def descend (T : Terrain V) (r : Ray) : Table V → ℕ → SearchResult V
  | .empty, _ => ⟨none, 1⟩
  | .leaf v, _ => ⟨if r.slope * (T.pt v).1 + r.offset < (T.pt v).2 then some v else none, 1⟩
  | .branch _ rows left right, i =>
    let row := rowAt rows i
    let next := if leftTest T r (left.lookup row.leftRank) then
      descend T r left row.leftRank else descend T r right row.rightRank
    ⟨next.answer, next.visits + 1⟩

def AnswerSpec (T : Terrain V) (r : Ray) (J : Finset V) : Option V → Prop
  | none => ∀ v ∈ J, ¬ r.Hits (T.pt v)
  | some v => FirstIn J (fun i => r.Hits (T.pt i)) v

theorem descend_visits_le (T : Terrain V) (r : Ray) (t : Table V) (i : ℕ) :
    (descend T r t i).visits ≤ t.depth + 1 := by
  induction t generalizing i with
  | empty => simp [descend, Table.depth]
  | leaf v => simp [descend, Table.depth]
  | branch marks rows left right ihL ihR =>
    by_cases hTest : leftTest T r (left.lookup (rowAt rows i).leftRank) = true
    · have h := ihL (rowAt rows i).leftRank
      have hl := Nat.le_max_left left.depth right.depth
      simp only [descend, ite_eq_left hTest, Table.depth]
      omega
    · have h := ihR (rowAt rows i).rightRank
      have hr := Nat.le_max_right left.depth right.depth
      simp only [descend, ite_eq_right hTest, Table.depth]
      omega

theorem descend_correct (T : Terrain V) (r : Ray) (t : Table V) (hTable : t.Valid T) :
    AnswerSpec T r t.vertices (descend T r t (rank t.marks r.slope)).answer := by
  induction t with
  | empty => exact fun v hv => (Finset.notMem_empty v hv).elim
  | leaf v =>
    by_cases h : r.Hits (T.pt v)
    · have he : r.slope * (T.pt v).1 + r.offset < (T.pt v).2 := h
      simp only [Table.vertices, descend, ite_eq_left he, AnswerSpec]
      exact ⟨Finset.mem_singleton_self v, h, fun w hw _ => (Finset.mem_singleton.mp hw).symm.le⟩
    · have he : ¬ r.slope * (T.pt v).1 + r.offset < (T.pt v).2 := h
      simp only [Table.vertices, descend, ite_eq_right he, AnswerSpec]
      intro w hw
      obtain rfl := Finset.mem_singleton.mp hw
      exact h
  | branch marks rows left right ihL ihR =>
    obtain ⟨hL, hR, hSep, _, hRows⟩ := hTable
    let i := rank marks r.slope
    let row := rowAt rows i
    have hlRank : row.leftRank = rank left.marks r.slope := (hRows r.slope).2.1
    have hrRank : row.rightRank = rank right.marks r.slope := (hRows r.slope).2.2
    have hWinner : WinnerSpec T left.vertices r.slope (left.lookup row.leftRank) := by
      rw [hlRank]
      exact left.lookup_spec T hL r.slope
    have hTest := leftTest_iff hWinner
    change AnswerSpec T r (left.vertices ∪ right.vertices)
      (descend T r (.branch marks rows left right) i).answer
    by_cases h : leftTest T r (left.lookup row.leftRank) = true
    · have he : (descend T r (.branch marks rows left right) i).answer =
          (descend T r left (rank left.marks r.slope)).answer := by
        change (if leftTest T r (left.lookup row.leftRank) then descend T r left row.leftRank
          else descend T r right row.rightRank).answer = _
        rw [ite_eq_left h, hlRank]
      rw [he]
      have hSpec := ihL hL
      cases hAnswer : (descend T r left (rank left.marks r.slope)).answer with
      | none =>
        rw [hAnswer] at hSpec
        obtain ⟨v, hv, hHit⟩ := hTest.mp h
        exact (hSpec v hv hHit).elim
      | some v =>
        rw [hAnswer] at hSpec
        refine ⟨Finset.mem_union.mpr (Or.inl hSpec.1), hSpec.2.1, ?_⟩
        intro w hw hHit
        rcases Finset.mem_union.mp hw with hwL | hwR
        · exact hSpec.2.2 w hwL hHit
        · exact (hSep v hSpec.1 w hwR).le
    · have he : (descend T r (.branch marks rows left right) i).answer =
          (descend T r right (rank right.marks r.slope)).answer := by
        change (if leftTest T r (left.lookup row.leftRank) then descend T r left row.leftRank
          else descend T r right row.rightRank).answer = _
        rw [ite_eq_right h, hrRank]
      rw [he]
      have hNoLeft : ∀ w ∈ left.vertices, ¬ r.Hits (T.pt w) :=
        fun w hw hHit => h (hTest.mpr ⟨w, hw, hHit⟩)
      have hSpec := ihR hR
      cases hAnswer : (descend T r right (rank right.marks r.slope)).answer with
      | none =>
        rw [hAnswer] at hSpec
        intro v hv
        exact (Finset.mem_union.mp hv).elim (hNoLeft v) (hSpec v)
      | some v =>
        rw [hAnswer] at hSpec
        refine ⟨Finset.mem_union.mpr (Or.inr hSpec.1), hSpec.2.1, ?_⟩
        intro w hw hHit
        exact (Finset.mem_union.mp hw).elim (fun hwL => (hNoLeft w hwL hHit).elim)
          (fun hwR => hSpec.2.2 w hwR hHit)

end ConvexLean.RayOracle
