import ConvexLean.OrdinaryTerrainLanguage
import ConvexLean.PathCompression

/-! Expand each ordinary state into one entry of a shared slope-ordered suffix. -/

namespace ConvexLean.OrdinaryDAG

open PathRepresentation OrdinarySuffix
open RaySearch (Terrain)
open scoped Classical

variable {n : ℕ}

abbrev Expanded (n : ℕ) := Node n ⊕ (Fin n × Fin n)

def Expanded.keep : Expanded n → Bool
  | .inl _ => true
  | .inr _ => false

def Expanded.label : Expanded n → Option (Fin n)
  | .inl x => x.label
  | .inr _ => none

def Expanded.rank : Expanded n → ℕ
  | .inl .source => 0
  | .inl .sink => (n + 1) * (n + 2)
  | .inl (.first u) | .inl (.turned _ u) => u.val * (n + 2) + 1
  | .inr (u, i) => u.val * (n + 2) + i.val + 2

noncomputable def entryAt (T : Terrain (Fin n)) (u v : Fin n) : ℕ :=
  entry (key T v) (key T u v) (outgoing T v)

inductive ExpandedStep (T : Terrain (Fin n)) : Expanded n → Expanded n → Prop
  | start (u : Fin n) : ExpandedStep T (.inl .source) (.inl (.first u))
  | second {u v : Fin n} (h : u < v) : ExpandedStep T (.inl (.first u)) (.inl (.turned u v))
  | finish (u v : Fin n) : ExpandedStep T (.inl (.turned u v)) (.inl .sink)
  | enter {u v : Fin n} {i : Fin n} (hi : i.val = entryAt T u v) (hBound : i.val < (outgoing T v).length) :
    ExpandedStep T (.inl (.turned u v)) (.inr (v, i))
  | skip {v j k} (he : k.val = j.val + 1) (hk : k.val < (outgoing T v).length) :
    ExpandedStep T (.inr (v, j)) (.inr (v, k))
  | exit {v w i} (h : (outgoing T v)[i.val]? = some w) : ExpandedStep T (.inr (v, i)) (.inl (.turned v w))

theorem ExpandedStep.advances {T : Terrain (Fin n)} {a b : Expanded n} (h : ExpandedStep T a b) :
    a.rank < b.rank := by
  cases h with
  | start u => simp [Expanded.rank]
  | second h =>
    simp only [Expanded.rank, Nat.add_lt_add_iff_right]
    exact Nat.mul_lt_mul_of_pos_right h (by omega)
  | finish u v =>
    have h : v.val + 1 ≤ n + 1 := by omega
    have hPow := Nat.mul_le_mul_right (n + 2) h
    rw [Nat.add_mul, Nat.one_mul] at hPow
    simp only [Expanded.rank]
    omega
  | enter hi hBound => simp [Expanded.rank]
  | skip he hk => simp [Expanded.rank, he]
  | @exit v w i h =>
    have hMem : w ∈ outgoing T v := List.mem_of_getElem? h
    have hvw := (outgoing_spec T v).1 w |>.mp hMem
    have hGap : v.val + 1 ≤ w.val := hvw
    have hProd := Nat.mul_le_mul_right (n + 2) hGap
    rw [Nat.add_mul, Nat.one_mul] at hProd
    have hI := i.isLt
    simp only [Expanded.rank]
    omega

def expanded (T : Terrain (Fin n)) : LabeledDAG (Expanded n) (Fin n) where
  arc := ExpandedStep T
  rank := Expanded.rank
  advances := ExpandedStep.advances
  label := Expanded.label
  source := .inl .source
  sink := .inl .sink
  source_ne_sink := by intro h; cases h
  source_empty := rfl
  sink_empty := rfl

theorem exit_spec (T : Terrain (Fin n)) (u v w : Fin n) :
    (v < w ∧ key T u v < key T v w) ↔ ∃ j : Fin n,
      entryAt T u v ≤ j.val ∧ (outgoing T v)[j.val]? = some w := by
  classical
  let xs := outgoing T v
  let e := entryAt T u v
  obtain ⟨hMem, hSort, hNo, hLen⟩ := outgoing_spec T v
  have hRoute := route_spec (key T v) (key T u v) xs w hSort hNo
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨j, ⟨hJ, ys, hY, _⟩, _⟩ := hRoute.mp ⟨(hMem w).mpr hA, hB⟩
    exact ⟨⟨j.val, j.isLt.trans_le hLen⟩, (CliquePrefix.SuffixList.route_iff.mp hY).1,
      (List.getElem?_eq_some_iff).mpr ⟨j.isLt, hJ⟩⟩
  · rintro ⟨i, hi, hElem⟩
    obtain ⟨hI, hRead⟩ := List.getElem?_eq_some_iff.mp hElem
    have hiBefore : i.val - e < (xs.drop e).length := by
      rw [List.length_drop]
      change i.val < xs.length at hI
      omega
    have hFound : w ∈ xs.drop e := by
      refine List.mem_iff_getElem.mpr ⟨i.val - e, hiBefore, ?_⟩
      have hIdx : e + (i.val - e) = i.val := Nat.add_sub_of_le hi
      simpa only [List.getElem_drop, hIdx] using (show xs[i.val]'hI = w from hRead)
    rw [show xs.drop e = xs.filter (fun x => decide (key T u v < key T v x)) from drop_entry _ _ _ hSort] at hFound
    obtain ⟨hM, hS⟩ := List.mem_filter.mp hFound
    exact ⟨(hMem w).mp hM, of_decide_eq_true hS⟩

theorem exit_unique (T : Terrain (Fin n)) (v : Fin n) {i j : Fin n} {w : Fin n}
    (hi : (outgoing T v)[i.val]? = some w) (hj : (outgoing T v)[j.val]? = some w) : i = j := by
  have hNo := (outgoing_spec T v).2.2.1
  obtain ⟨hI, hReadI⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hJ, hReadJ⟩ := List.getElem?_eq_some_iff.mp hj
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hLt | he | hGt
  · exact ((List.pairwise_iff_getElem.mp hNo _ _ hI hJ hLt) (hReadI.trans hReadJ.symm)).elim
  · exact he
  · exact ((List.pairwise_iff_getElem.mp hNo _ _ hJ hI hGt) (hReadJ.trans hReadI.symm)).elim

def choiceAt (v : Fin n) (i : ℕ) : Expanded n :=
  .inr (v, if h : i < n then ⟨i, h⟩ else v)

theorem choiceAt_val (v i : Fin n) : choiceAt v i.val = .inr (v, i) := by simp [choiceAt, i.isLt]

private theorem walk_map {A B : Type*} {ra : A → A → Prop} {rb : B → B → Prop} (f : A → B)
    (hf : ∀ {a b}, ra a b → rb (f a) (f b)) {a b : A} {xs : List A} (h : Walk ra a b xs) :
    Walk rb (f a) (f b) (xs.map f) := by
  induction h with
  | nil => exact .nil _
  | cons hArc _ ih => exact .cons (hf hArc) ih

theorem choiceWalk_shape {T : Terrain (Fin n)} {v i : Fin n} {w : Node n} {mid : List (Expanded n)}
    (he : ∀ a ∈ mid, Expanded.keep a = false)
    (h : Walk (ExpandedStep T) (.inr (v, i)) (.inl w) (mid ++ [.inl w])) :
    ∃ j : Fin n, ∃ u : Fin n, w = .turned v u ∧ (outgoing T v)[j.val]? = some u ∧ i ≤ j ∧
      mid = (List.range' (i.val + 1) (j.val - i.val)).map (choiceAt v) := by
  induction mid generalizing v i with
  | nil =>
    cases h with
    | cons hStep hTail =>
      cases hTail
      cases hStep with
      | exit hExit => exact ⟨i, _, rfl, hExit, le_rfl, by simp⟩
  | cons a rest ih =>
    have ha := he a List.mem_cons_self
    cases a with
    | inl a => simp [Expanded.keep] at ha
    | inr c =>
      obtain ⟨v', k⟩ := c
      cases h with
      | cons hStep hTail =>
        cases hStep with
        | skip hk hBound =>
          obtain ⟨j, u, hw, hGet, hki, hRest⟩ := ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) hTail
          have hLe : k.val ≤ j.val := hki
          have hDiff : j.val - i.val = j.val - k.val + 1 := by omega
          refine ⟨j, u, hw, hGet, (show i.val ≤ j.val by omega), ?_⟩
          rw [hDiff, List.range'_succ, List.map_cons, ← hk, choiceAt_val, hRest]

theorem choiceWalk_exists {T : Terrain (Fin n)} {v i j u : Fin n}
    (hOrder : i ≤ j) (hGet : (outgoing T v)[j.val]? = some u) :
    let mid := (List.range' (i.val + 1) (j.val - i.val)).map (choiceAt v)
    (∀ a ∈ mid, Expanded.keep a = false) ∧
      Walk (ExpandedStep T) (.inr (v, i)) (.inl (.turned v u)) (mid ++ [.inl (.turned v u)]) := by
  let mid := (List.range' (i.val + 1) (j.val - i.val)).map (choiceAt v)
  have hb : j.val < (outgoing T v).length := (List.getElem?_eq_some_iff.mp hGet).1
  constructor
  · intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    rfl
  · let count := (outgoing T v).length
    have hx : CliquePrefix.SuffixList.Route count i.val j.val (List.range' (i.val + 1) (j.val - i.val)) :=
      CliquePrefix.SuffixList.route_iff.mpr ⟨hOrder, hb, rfl⟩
    have hMap {x y : ℕ} (hy : CliquePrefix.SuffixList.step count x y) :
        ExpandedStep T (choiceAt v x) (choiceAt v y) := by
      obtain ⟨hEq, hB⟩ := hy
      have hn := (outgoing_spec T v).2.2.2
      have hyN : y < n := hB.trans_le hn
      have hxN : x < n := by omega
      unfold choiceAt
      simp only [dite_eq_left hxN, dite_eq_left hyN]
      exact .skip hEq hB
    have hPath : Walk (ExpandedStep T) (.inr (v, i)) (.inr (v, j)) mid := by
      have hh := walk_map (choiceAt v) (fun hy => hMap hy) hx.1
      simpa only [mid, choiceAt_val] using hh
    exact hPath.append (.cons (.exit hGet) (.nil _))

theorem expanded_walk_direct {T : Terrain (Fin n)} {a b : Node n}
    (h : Walk (ExpandedStep T) (.inl a) (.inl b) [.inl b]) : Step T a b := by
  cases h with
  | cons hArc hTail =>
    cases hTail
    cases hArc with
    | start u => exact .start u
    | second h => exact .second h
    | finish u v => exact .finish u v

theorem expanded_walk_choices {T : Terrain (Fin n)} {a b : Node n} {v i : Fin n} {rest : List (Expanded n)}
    (he : ∀ x ∈ rest, Expanded.keep x = false)
    (h : Walk (ExpandedStep T) (.inl a) (.inl b) ((.inr (v, i) :: rest) ++ [.inl b])) :
    ∃ u w j : Fin n, a = .turned u v ∧ b = .turned v w ∧ i.val = entryAt T u v ∧
      entryAt T u v ≤ j.val ∧ (outgoing T v)[j.val]? = some w ∧
      rest = (List.range' (i.val + 1) (j.val - i.val)).map (choiceAt v) := by
  cases h with
  | cons hArc hTail =>
    cases hArc with
    | enter hi _ =>
      obtain ⟨j, w, rfl, hJ, hLe, hTail⟩ := choiceWalk_shape he hTail
      exact ⟨_, w, j, rfl, rfl, hi, hi ▸ hLe, hJ, hTail⟩

theorem expanded_hop_iff (T : Terrain (Fin n)) (a b : Node n) :
    Hop Expanded.keep (ExpandedStep T) (.inl a) (.inl b) ↔ Step T a b := by
  constructor
  · rintro ⟨_, _, mid, he, hPath⟩
    cases mid with
    | nil => exact expanded_walk_direct hPath
    | cons x xs =>
      have hx := he x List.mem_cons_self
      cases x with
      | inl x => simp [Expanded.keep] at hx
      | inr s =>
        obtain ⟨v, i⟩ := s
        obtain ⟨u, w, j, rfl, rfl, _, hLe, hGet, _⟩ := expanded_walk_choices
          (fun x hx => he x (List.mem_cons_of_mem _ hx)) hPath
        obtain ⟨hBefore, hSlope⟩ := (exit_spec T u v w).mpr ⟨j, hLe, hGet⟩
        exact .advance hBefore hSlope
  · intro h
    have direct {a b : Node n} (hStep : ExpandedStep T (.inl a) (.inl b)) :
        Hop Expanded.keep (ExpandedStep T) (.inl a) (.inl b) :=
      ⟨rfl, rfl, [], by simp, .cons hStep (.nil _)⟩
    cases h with
    | start u => exact direct (.start u)
    | second h => exact direct (.second h)
    | finish u v => exact direct (.finish u v)
    | @advance u v w hvw hTurn =>
      obtain ⟨j, he, hGet⟩ := (exit_spec T u v w).mp ⟨hvw, hTurn⟩
      have hJ := (List.getElem?_eq_some_iff.mp hGet).1
      have hI : entryAt T u v < (outgoing T v).length := he.trans_lt hJ
      let i : Fin n := ⟨entryAt T u v, hI.trans_le (outgoing_spec T v).2.2.2⟩
      obtain ⟨hList, hPath⟩ := choiceWalk_exists (show i ≤ j from he) hGet
      refine ⟨rfl, rfl, .inr (v, i) :: _, ?_, .cons (.enter rfl hI) hPath⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hList x hx

private theorem direct_no_intermediate {T : Terrain (Fin n)} {a b : Node n}
    (h : Walk (ExpandedStep T) (.inl a) (.inl b) [.inl b]) :
    ¬ ∃ u v w, a = .turned u v ∧ b = .turned v w := by
  cases h with
  | cons hArc hTail =>
    cases hTail
    cases hArc <;> simp

theorem expanded_hops_unique (T : Terrain (Fin n)) : UniqueHops Expanded.keep (ExpandedStep T) := by
  intro a b A B ha hb hA hB pa pb
  obtain (a | a) := a <;> obtain (b | b) := b <;> simp_all only [Expanded.keep, Bool.false_eq_true]
  have different {X Y} (hX : ∀ x ∈ X, Expanded.keep x = false) (hY : ∀ y ∈ Y, Expanded.keep y = false)
      (pX : Walk (ExpandedStep T) (.inl a) (.inl b) (X ++ [.inl b]))
      (pY : Walk (ExpandedStep T) (.inl a) (.inl b) (Y ++ [.inl b])) (h : X = [] ∨ Y = []) : X = Y := by
    rcases h with h | h
    · subst X
      cases Y with
      | nil => rfl
      | cons y ys =>
        have hy := hY y List.mem_cons_self
        cases y with
        | inl y => simp [Expanded.keep] at hy
        | inr s =>
          obtain ⟨v, i⟩ := s
          obtain ⟨u, w, _, ha, hb, _⟩ := expanded_walk_choices (fun x hx => hY x (List.mem_cons_of_mem _ hx)) pY
          exact (direct_no_intermediate pX ⟨u, v, w, ha, hb⟩).elim
    · subst Y
      cases X with
      | nil => rfl
      | cons x xs =>
        have hx := hX x List.mem_cons_self
        cases x with
        | inl x => simp [Expanded.keep] at hx
        | inr s =>
          obtain ⟨v, i⟩ := s
          obtain ⟨u, w, _, ha, hb, _⟩ := expanded_walk_choices (fun x hx => hX x (List.mem_cons_of_mem _ hx)) pX
          exact (direct_no_intermediate pY ⟨u, v, w, ha, hb⟩).elim
  by_cases h : A = [] ∨ B = []
  · exact different hA hB pa pb h
  · cases A with
    | nil => exact (h (Or.inl rfl)).elim
    | cons x xs =>
      cases B with
      | nil => exact (h (Or.inr rfl)).elim
      | cons y ys =>
        have hx := hA x List.mem_cons_self
        have hy := hB y List.mem_cons_self
        cases x with
        | inl x => simp [Expanded.keep] at hx
        | inr s =>
          cases y with
          | inl y => simp [Expanded.keep] at hy
          | inr t =>
            obtain ⟨v, i⟩ := s
            obtain ⟨q, k⟩ := t
            obtain ⟨u, w, j, rfl, rfl, hI, _, hJ, rfl⟩ := expanded_walk_choices
              (fun x hx => hA x (List.mem_cons_of_mem _ hx)) pa
            obtain ⟨u', w', j', ha', hb', hK, _, hJ', rfl⟩ := expanded_walk_choices
              (fun x hx => hB x (List.mem_cons_of_mem _ hx)) pb
            obtain ⟨rfl, rfl⟩ := Node.turned.inj ha'
            obtain ⟨_, rfl⟩ := Node.turned.inj hb'
            have hij : i = k := Fin.ext (hI.trans hK.symm)
            have hjj : j = j' := exit_unique T v hJ hJ'
            rw [hij, hjj]

private theorem contract_shape {T : Terrain (Fin n)} {first last : Expanded n} {xs : List (Expanded n)}
    (h : Walk (Hop Expanded.keep (ExpandedStep T)) first last xs) : ∀ a : Node n, first = .inl a →
      ∃ b : Node n, ∃ ys : List (Node n), last = .inl b ∧ xs = ys.map Sum.inl ∧ Walk (Step T) a b ys := by
  induction h with
  | nil u => rintro a rfl; exact ⟨a, [], rfl, rfl, .nil _⟩
  | @cons s v t vs hArc _ ih =>
    intro a hs
    subst s
    have hv := hArc.2.1
    cases v with
    | inr v => simp [Expanded.keep] at hv
    | inl v =>
      obtain ⟨b, ys, rfl, rfl, hTail⟩ := ih v rfl
      exact ⟨b, v :: ys, rfl, rfl, .cons ((expanded_hop_iff T a v).mp hArc) hTail⟩

private theorem read_embedding (T : Terrain (Fin n)) (xs : List (Node n)) :
    (expanded T).read (xs.map Sum.inl) = (contracted T).read xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [LabeledDAG.read, List.map_cons, expanded, Expanded.label, contracted, List.filterMap_cons] at ih ⊢
    rw [ih]

theorem expanded_represents (T : Terrain (Fin n)) : (expanded T).Represents (Word T) := by
  intro w
  rw [← contracted_represents T w, ← (expanded T).contracted_spells_iff Expanded.keep rfl rfl
    (fun a ha => by cases a <;> simp_all [expanded, Expanded.label, Expanded.keep])]
  constructor
  · rintro ⟨xs, hPath, hRead⟩
    obtain ⟨b, ys, hB, rfl, hWalk⟩ := contract_shape hPath .source rfl
    have hb : b = .sink := (Sum.inl.inj hB).symm
    subst b
    change (expanded T).read (ys.map Sum.inl) = w at hRead
    exact ⟨ys, hWalk, (read_embedding T ys).symm.trans hRead⟩
  · rintro ⟨ys, hWalk, hRead⟩
    refine ⟨ys.map Sum.inl, walk_map Sum.inl (fun h => (expanded_hop_iff T _ _).mpr h) hWalk, ?_⟩
    exact (read_embedding T ys).trans hRead

theorem expanded_unambiguous (T : Terrain (Fin n)) : (expanded T).Unambiguous := by
  apply (expanded T).unambiguous_of_contracted Expanded.keep rfl rfl
    (fun a ha => by cases a <;> simp_all [expanded, Expanded.label, Expanded.keep]) (expanded_hops_unique T)
  intro xs ys hx hy hRead
  obtain ⟨b, bs, hb, rfl, hBs⟩ := contract_shape hx .source rfl
  obtain ⟨c, cs, hc, rfl, hCs⟩ := contract_shape hy .source rfl
  have hB : b = .sink := (Sum.inl.inj hb).symm
  have hC : c = .sink := (Sum.inl.inj hc).symm
  subst b c
  change (expanded T).read (bs.map Sum.inl) = (expanded T).read (cs.map Sum.inl) at hRead
  rw [read_embedding, read_embedding] at hRead
  exact congrArg (List.map Sum.inl) (contracted_unambiguous T bs cs hBs hCs hRead)

theorem expanded_polygon (P : Input n) (p : Fin n) (hGP : Projection.GeneralPosition P)
    (w : List (Fin (Nat.card (Projection.RightVertex P p)))) :
    let vs := w.map (CutDAGAdapter.terrainIndex P p hGP)
    (expanded (orderedTerrain P p hGP)).Spells w ↔ 2 ≤ vs.length ∧ CCW P (p :: Projection.indices vs) ∧
      InConvexPosition (pts P (p :: Projection.indices vs).toFinset) :=
  (expanded_represents (orderedTerrain P p hGP) w).trans (word_polygon P p hGP w)

def nodeName (n : ℕ) : Node n ≃ Option (Option (Fin n ⊕ Fin n × Fin n)) where
  toFun
    | .source => none
    | .sink => some none
    | .first u => some (some (.inl u))
    | .turned u v => some (some (.inr (u, v)))
  invFun
    | none => .source
    | some none => .sink
    | some (some (.inl u)) => .first u
    | some (some (.inr pair)) => .turned pair.1 pair.2
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with (_ | (_ | u | ⟨u, v⟩)) <;> rfl

instance ordinaryNodeFinite : Fintype (Node n) := Fintype.ofEquiv _ (nodeName n).symm

theorem expanded_card (n : ℕ) : Fintype.card (Expanded n) = 2 + n + 2 * n ^ 2 := by
  have h := Fintype.card_congr (nodeName n)
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_prod] at h ⊢
  rw [h]
  ring

noncomputable def possibleArc (T : Terrain (Fin n))
    (i : Fin n ⊕ (Fin 5 × Fin n × Fin n)) : Expanded n × Expanded n :=
  match i with
  | .inl u => (.inl .source, .inl (.first u))
  | .inr (tag, a, b) =>
    match tag.val with
    | 0 => (.inl (.first a), .inl (.turned a b))
    | 1 => (.inl (.turned a b), .inl .sink)
    | 2 => (.inl (.turned a b), choiceAt b (entryAt T a b))
    | 3 => (.inr (a, b), choiceAt a (b.val + 1))
    | _ => (.inr (a, b), .inl (match (outgoing T a)[b.val]? with
          | some w => .turned a w
          | none => .sink))

theorem expanded_arc_mem {T : Terrain (Fin n)} {a b : Expanded n} (h : ExpandedStep T a b) :
    ∃ i, possibleArc T i = (a, b) := by
  cases h with
  | start u => exact ⟨.inl u, rfl⟩
  | @second u v h => exact ⟨.inr (0, u, v), rfl⟩
  | finish u v => exact ⟨.inr (1, u, v), rfl⟩
  | @enter u v i hi _ => exact ⟨.inr (2, u, v), by simp [possibleArc, ← hi, choiceAt_val]⟩
  | @skip v j k he _ => exact ⟨.inr (3, v, j), by simp [possibleArc, ← he, choiceAt_val]⟩
  | @exit v w i h => exact ⟨.inr (4, v, i), by simp [possibleArc, h]⟩

theorem expanded_size (T : Terrain (Fin n)) :
    Fintype.card (Expanded n) + (Finset.univ.filter (fun e : Expanded n × Expanded n => ExpandedStep T e.1 e.2)).card ≤
      2 + 2 * n + 7 * n ^ 2 := by
  classical
  have hContain : (Finset.univ.filter (fun e : Expanded n × Expanded n => ExpandedStep T e.1 e.2)) ⊆
      Finset.univ.image (possibleArc T) := by
    intro e he
    obtain ⟨x, hx⟩ := expanded_arc_mem (Finset.mem_filter.mp he).2
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simpa using hx⟩
  have hCard := (Finset.card_le_card hContain).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hCard
  rw [expanded_card]
  have he : 5 * (n * n) = 5 * n ^ 2 := by ring
  rw [he] at hCard
  omega

end ConvexLean.OrdinaryDAG
