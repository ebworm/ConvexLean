import ConvexLean.EmptyTriangleClockwiseModel
import ConvexLean.EmptyTriangleDualInitial

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualSweep (Lines Parents initialCut bayStop)
open EmptyTriangleDualBayGeometry (Frontier leftmostFrontier leftmost_valid bayStop_upper_correct)

variable {n : Nat} {P : Input n}

def TailComplete (F : Frontier P) (ordered : List (Fin n)) : Prop :=
  ∀ a ∈ ordered, ∀ b, F.ahead a b → b ∈ ordered

theorem buildIndex_cons (parents : Parents n) (a : Fin n) (ordered : List (Fin n)) :
    (buildIndex parents (a::ordered)).out =
      (buildIndex parents ordered).out.insert ((parents.get a).elim .root Edge.upper) a (parents.get a) := by
  simp [buildIndex,List.reverse_cons,List.foldl_append]

theorem buildIndex_model_suffix {F : Frontier P} (hChron : F.chronological)
    (hGP : Projection.GeneralPosition P) (L : Lines n)
    (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c))
    (hSlopeOrder : ∀ a b, F.ahead a b → (P.pt a).1 < (P.pt b).1)
    (parents : Parents n) (hParents : F.upperParentModel parents) (ordered : List (Fin n))
    (hOrder : ordered.Pairwise F.ahead) (hComplete : TailComplete F ordered) :
    Nonempty (Model P (buildIndex parents ordered).out ordered parents) := by
  induction ordered with
  | nil => exact ⟨Model.empty P parents⟩
  | cons a xs ih =>
    obtain ⟨hTop,hOrderXs⟩ := List.pairwise_cons.mp hOrder
    have hFresh : a ∉ xs := fun h => (Nat.lt_irrefl _) (hTop a h)
    have hUnique : xs.Nodup := hOrderXs.imp (fun {i j} h => show i ≠ j from fun he => (Nat.lt_irrefl _) (he ▸ h))
    have hXs : TailComplete F xs := by
      intro i hi j hj
      rcases List.mem_cons.mp (hComplete i (List.mem_cons_of_mem _ hi) j hj) with rfl | hj'
      · exact False.elim ((Nat.lt_irrefl _) ((hTop i hi).trans hj))
      · exact hj'
    have hLater (j : Fin n) (h : F.ahead a j) : j ∈ xs := by
      rcases List.mem_cons.mp (hComplete a List.mem_cons_self j h) with rfl | hj
      · exact False.elim ((Nat.lt_irrefl _) h)
      · exact hj
    have hModel := hParents a
    rw [buildIndex_cons]
    cases hp : parents.get a with
    | none =>
      cases xs with
      | nil =>
        exact (Model.empty P parents).insert_upper_first
          (.here (hit := ⟨.root,none⟩) rfl rfl True.intro True.intro) hp.symm (by simp) (by simp)
      | cons c cs =>
        rw [hp] at hModel
        exact False.elim (hModel c (hTop c List.mem_cons_self) (hSlopeOrder a c (hTop c List.mem_cons_self)))
    | some p =>
      rw [hp] at hModel
      obtain ⟨m⟩ := ih hOrderXs hXs
      have hMemP := hLater p hModel.ahead
      cases xs with
      | nil => exact (List.not_mem_nil hMemP).elim
      | cons c cs =>
        have hAheadC : F.ahead a c := hTop c List.mem_cons_self
        have hFirst : m.shape.first = some c := by
          have hh := m.shape.head_leaves
          rw [m.leaves] at hh
          exact Option.some.inj hh.symm
        have hExpected : F.BayResult a c (some p) := by
          have hPc : c = p ∨ F.ahead c p := by
            rcases List.mem_cons.mp hMemP with he | hm
            · exact Or.inl he.symm
            · exact Or.inr ((List.pairwise_cons.mp hOrderXs).1 p hm)
          refine ⟨hPc,hModel.steeper,fun j hj => ?_⟩
          apply hModel.first j
          rcases hj with rfl | hj
          · exact hAheadC
          · exact hAheadC.trans hj
        have hActual := bayStop_upper_correct F hChron L hSlope hTurn parents hParents a c hAheadC (n+1) (by omega)
        have hBest : (bayStop L true parents a (n+1) m.shape.first).out = some p := by
          rw [hFirst]
          exact bay_result_unique hGP hActual hExpected
        have hOldStops (j) (hj : j ∈ m.shape.joints) : parents.get j = ((buildIndex parents (c::cs)).out.joints.get j).stop := by
          have hLoc := m.indexed.joints_leaf hj
          rw [m.leaves,List.mem_append] at hLoc
          rcases hLoc with hLoc | hLoc
          · obtain ⟨k,hk,he⟩ := List.mem_map.mp hLoc
            exact (m.stops j ((Option.some.inj he) ▸ hk)).symm
          · simp at hLoc
        have hJ := m.indexed.bayStop_mem_upperLines L parents a (n+1) hOldStops hBest
        have hStop (i j) (h : ((buildIndex parents (c::cs)).out.joints.get i).stop = some j) : F.UpperStop i j := by
          have hi : i ∈ c::cs := by
            by_contra hi
            have hNone := m.unused_stops i hi
            rw [hNone] at h
            cases h
          have he := hParents i
          rw [← m.stops i hi,h] at he
          exact he
        have hAhead (i) (hi : some i ∈ m.shape.leaves) : F.ahead a i := by
          rw [m.leaves,List.mem_append] at hi
          rcases hi with hi | hi
          · obtain ⟨k,hk,he⟩ := List.mem_map.mp hi
            exact hTop i ((Option.some.inj he) ▸ hk)
          · simp at hi
        have hWindow := m.indexed.initial_window hChron hGP m.timed hJ hModel hAhead hStop
        exact m.insert_upper_first hWindow hp.symm hUnique hFresh

theorem buildInitialUpper_model (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    Nonempty (Model P (buildIndex (initialCut L ordered).out.upper ordered).out ordered (initialCut L ordered).out.upper) := by
  classical
  let F := leftmostFrontier P ordered hSorted hComplete hx
  have hValid := leftmost_valid L ordered hSorted hComplete hx hTurn
  have hN : ordered.Nodup := hSorted.imp (fun {a b} h he => h.ne (congrArg (fun i => (P.pt i).1) he))
  have hRank : ordered.Pairwise F.ahead := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    change ordered.idxOf ordered[a] < ordered.idxOf ordered[b]
    rw [hN.idxOf_getElem a ha,hN.idxOf_getElem b hb]
    exact hab
  have hSlopeOrder (a b : Fin n) (hab : F.ahead a b) : (P.pt a).1 < (P.pt b).1 := by
    change ordered.idxOf a < ordered.idxOf b at hab
    have ha := List.idxOf_lt_length_of_mem (hComplete a)
    have hb := List.idxOf_lt_length_of_mem (hComplete b)
    simpa [ha,hb] using List.pairwise_iff_getElem.mp hSorted _ _ ha hb hab
  exact buildIndex_model_suffix hValid.chronology hGP L hSlope hTurn hSlopeOrder _ hValid.upper ordered hRank
    (fun _ _ b _ => hComplete b)

end ConvexLean.EmptyTriangleClockwiseIndex
