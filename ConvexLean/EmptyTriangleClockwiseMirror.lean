import ConvexLean.EmptyTriangleClockwiseBuild

namespace ConvexLean.EmptyTriangleClockwiseIndex

open EmptyTriangleDualBayGeometry (Frontier crossing)
open EmptyTriangleDualSweep (Lines Parents bayStop initialCut replaceContact)
open EmptyTriangleDualHorizon (initialLower initialUpper suffixContactsBy)

variable {n : Nat} {P : Input n}

noncomputable def antipodal (P : Input n) : Input n :=
  ⟨fun a => (-(P.pt a).1,-(P.pt a).2),fun _ _ h =>
    P.distinct (Prod.ext (neg_injective (congrArg Prod.fst h)) (neg_injective (congrArg Prod.snd h)))⟩

def reverseLines (L : Lines n) : Lines n := ⟨fun i => -L.slope i,L.leftTurn⟩

@[simp] theorem antipodal_crossing (P : Input n) (a b : Fin n) : crossing (antipodal P) a b = crossing P a b := by
  unfold crossing slope antipodal
  rw [show -(P.pt b).2 - -(P.pt a).2 = -((P.pt b).2-(P.pt a).2) by ring,
    show -(P.pt b).1 - -(P.pt a).1 = -((P.pt b).1-(P.pt a).1) by ring, neg_div_neg_eq]

@[simp] theorem antipodal_orient (P : Input n) (a b c : Fin n) :
    orient ((antipodal P).pt a) ((antipodal P).pt b) ((antipodal P).pt c) = orient (P.pt a) (P.pt b) (P.pt c) := by
  unfold antipodal orient
  ring

def mirror (F : Frontier P) : Frontier (antipodal P) where
  position := fun a => n-1-F.position a
  positionsDistinct := fun a b h => F.positionsDistinct (by
    change n-1-F.position a = n-1-F.position b at h
    have hA := F.positionBound a
    have hB := F.positionBound b
    omega)
  positionBound := fun a => by have h := F.positionBound a; omega
  distinctSlopes := fun a b h => F.distinctSlopes (neg_injective h)

@[simp] theorem mirror_ahead (F : Frontier P) (a b : Fin n) : (mirror F).ahead a b ↔ F.ahead b a := by
  have ha := F.positionBound a
  have hb := F.positionBound b
  change n-1-F.position a < n-1-F.position b ↔ F.position b < F.position a
  omega

@[simp] theorem mirror_future (F : Frontier P) (a b : Fin n) : (mirror F).future a b ↔ F.future a b := by
  simp only [Frontier.future,mirror_ahead]
  simp only [antipodal,neg_lt_neg_iff]
  tauto

@[simp] theorem mirror_past (F : Frontier P) (a b : Fin n) : (mirror F).past a b ↔ F.past a b := by
  simp only [Frontier.past,mirror_ahead]
  simp only [antipodal,neg_lt_neg_iff]
  tauto

theorem mirror_chronological (F : Frontier P) (h : F.chronological) : (mirror F).chronological := by
  intro a b c hPast hFuture
  simpa using h a b c ((mirror_past F a b).mp hPast) ((mirror_future F a c).mp hFuture)

theorem mirror_ready (F : Frontier P) {a b : Fin n} (h : F.Ready a b) : (mirror F).Ready b a := by
  have ha := F.positionBound a
  have hb := F.positionBound b
  have hAdj := h.adjacent
  refine ⟨?_,by simpa [antipodal] using h.steeper,?_,?_⟩
  · change n-1-F.position a = n-1-F.position b+1
    omega
  · intro i hi hFuture
    simpa using h.firstB i hi ((mirror_future F b i).mp hFuture)
  · intro i hi hFuture
    simpa using h.firstA i hi ((mirror_future F a i).mp hFuture)

@[simp] theorem mirror_exchange (F : Frontier P) (a b : Fin n) : mirror (F.exchange a b) = (mirror F).exchange b a := by
  unfold mirror Frontier.exchange
  congr 1
  funext i
  change n-1-F.position ((Equiv.swap a b) i) = n-1-F.position ((Equiv.swap b a) i)
  rw [Equiv.swap_comm a b]

theorem mirror_parent_model (F : Frontier P) (parents : Parents n) :
    (mirror F).upperParentModel parents ↔ F.lowerParentModel parents := by
  unfold Frontier.upperParentModel Frontier.lowerParentModel
  apply forall_congr'
  intro c
  cases hp : parents.get c with
  | none =>
    simp only [Frontier.noUpperStop,Frontier.noLowerStop,mirror_ahead]
    simp [antipodal]
  | some u =>
    constructor
    · rintro ⟨ha,hx,hFirst⟩
      exact ⟨(mirror_ahead F c u).mp ha,by simpa [antipodal] using hx,
        fun d hd hdx => by simpa using hFirst d ((mirror_ahead F c d).mpr hd) (by simpa [antipodal] using hdx)⟩
    · rintro ⟨ha,hx,hFirst⟩
      exact ⟨(mirror_ahead F c u).mpr ha,by simpa [antipodal] using hx,
        fun d hd hdx => by simpa using hFirst d ((mirror_ahead F c d).mp hd) (by simpa [antipodal] using hdx)⟩

theorem reverse_bayStop (L : Lines n) (parents : Parents n) (a : Fin n) (fuel : Nat) (start : Option (Fin n)) :
    bayStop (reverseLines L) true parents a fuel start = bayStop L false parents a fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    cases start with
    | none => rfl
    | some i =>
      have h := ih (parents.get i)
      simp only [reverseLines] at h
      simp [bayStop,reverseLines,h]

private theorem initial_lower_as_reverse (L : Lines n) (ordered : List (Fin n)) :
    (initialCut L ordered).out.lower = (initialCut (reverseLines L) ordered.reverse).out.upper := by
  change replaceContact ((initialLower L.leftTurn ordered).out.2.map
      (fun (a,b) => (OrderDual.ofDual a,b.map OrderDual.ofDual))) (Vector.replicate n none) = _
  change _ = replaceContact (initialUpper L.leftTurn ordered.reverse).out.2 (Vector.replicate n none)
  have hMap : (fun e : (Fin n)ᵒᵈ × Option ((Fin n)ᵒᵈ) => (OrderDual.ofDual e.1,e.2.map OrderDual.ofDual)) = id := by
    funext e
    obtain ⟨a,b⟩ := e
    cases b <;> rfl
  have hRows := (congrArg (fun f => (initialLower L.leftTurn ordered).out.2.map f) hMap).trans (List.map_id _)
  rw [hRows]
  unfold initialLower initialUpper
  have hOrder : ordered.reverse.map OrderDual.toDual = ordered.reverse := List.map_id _
  rw [hOrder]
  rfl

theorem buildInitialLower_model (L : Lines n) (ordered : List (Fin n))
    (hSorted : ordered.Pairwise fun a b => (P.pt a).1 < (P.pt b).1)
    (hComplete : ∀ a, a ∈ ordered) (hx : Function.Injective fun i => (P.pt i).1)
    (hGP : Projection.GeneralPosition P) (hSlope : ∀ a b, L.slope a < L.slope b ↔ (P.pt a).1 < (P.pt b).1)
    (hTurn : ∀ a b c, L.leftTurn a b c = true ↔ 0 < orient (P.pt a) (P.pt b) (P.pt c)) :
    Nonempty (Model (antipodal P) (buildIndex (initialCut L ordered).out.lower ordered.reverse).out
      ordered.reverse (initialCut L ordered).out.lower) := by
  rw [initial_lower_as_reverse]
  apply buildInitialUpper_model
  · have hRev : ordered.reverse.Pairwise (fun a b => (P.pt b).1 < (P.pt a).1) := List.pairwise_reverse.mpr hSorted
    simpa [antipodal] using hRev
  · exact fun a => List.mem_reverse.mpr (hComplete a)
  · exact fun a b he => hx (neg_injective he)
  · intro a b c ha hb hc
    simpa using hGP a b c ha hb hc
  · intro i j
    change -L.slope i < -L.slope j ↔ -(P.pt i).1 < -(P.pt j).1
    rw [neg_lt_neg_iff,neg_lt_neg_iff,hSlope]
  · simpa [reverseLines] using hTurn

end ConvexLean.EmptyTriangleClockwiseIndex
