import ConvexLean.MarkedRotation
import ConvexLean.TurnBounds
import ConvexLean.ChainReplacement

/-! The two chains of the single-mark search in the fixed mark frame. -/

noncomputable section

namespace ConvexLean.ShortMark

open PackedCounts (Mark)
open ChainReplacement (Edge Feasible key key_lt_key)

variable {n U : Nat}

def reflected (P : Input n) : Input n where
  pt i := reflect (P.pt i)
  distinct := reflect_injective.comp P.distinct

theorem reflected_position_iff (P : Input n) (s : Finset (Fin n)) :
    InConvexPosition (pts (reflected P) s) ↔ InConvexPosition (pts P s) := by
  have hi : pts (reflected P) s = reflectMap '' pts P s := by
    rw [pts, pts, Set.image_image]
    rfl
  rw [hi]
  exact position_linear_image_iff _ reflect_injective _

theorem reflected_ccw_iff (P : Input n) (vertices : List (Fin n)) :
    CCW (reflected P) vertices ↔ CW P vertices := by
  have he (a b c : Fin n) :
      orient ((reflected P).pt a) ((reflected P).pt b) ((reflected P).pt c) =
        -orient (P.pt a) (P.pt b) (P.pt c) := orient_reflect ..
  simp only [CCW, CW, he, neg_pos]

theorem frame_x_injective (P : Input n) (mark : Mark n)
    (hx : Function.Injective fun i => (P.pt i).1) (hvalid : mark.Valid P) :
    Function.Injective fun i => ((mark.frame P).pt i).1 := by
  cases hm : mark.slope with
  | none => simpa [Mark.frame, hm] using hx
  | some t => simpa [Mark.frame, hm] using framed_x_injective P t hx (hvalid t hm)

theorem frame_position_iff (P : Input n) (mark : Mark n) (s : Finset (Fin n)) :
    InConvexPosition (pts (mark.frame P) s) ↔ InConvexPosition (pts P s) := by
  cases hm : mark.slope with
  | none => simp [Mark.frame, hm]
  | some t => simpa [Mark.frame, hm] using position_framed_iff P t s

theorem frame_ccw_iff (P : Input n) (mark : Mark n) (vertices : List (Fin n)) :
    CCW (mark.frame P) vertices ↔ CCW P vertices := by
  cases hm : mark.slope with
  | none => simp [Mark.frame, hm]
  | some t => simpa [Mark.frame, hm] using ccw_framed_iff P t vertices

theorem polygon_size_le (P : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (hU : ChainBound P U) (s : Finset (Fin n)) (hpos : InConvexPosition (pts P s))
    (hsize : 2 ≤ s.card) : s.card ≤ 2 * U := by
  obtain ⟨p, q, lower, upper, hch, hset⟩ := position_split_chains P s hx hpos hsize
  have hl := hU _ hch.lowerSorted (Or.inl hch.lowerTurns)
  have hu := hU _ hch.upperSorted (Or.inr hch.upperTurns)
  have hc := List.toFinset_card_of_nodup hch.nodup_join
  rw [hset] at hc
  simp only [List.length_cons, List.length_append, List.length_reverse] at hl hu hc
  omega

/-- The cutoff is in original coordinates, so the same bound applies to
arbitrary finite frames and to reflection within a frame. -/
theorem feasible_length_le (P Q : Input n) (hx : Function.Injective fun i => (P.pt i).1)
    (hU : ChainBound P U) (hpos : ∀ s, InConvexPosition (pts Q s) → InConvexPosition (pts P s))
    {p q : Fin n} {es : List (Edge n)} (h : Feasible Q Finset.univ p ⊥ q es) :
    es.length ≤ 2 * U := by
  have hU0 : 2 ≤ 2 * U := by
    have he := directed_path_length_add_two_le P hx hU (Scan.Path.nil p) List.Pairwise.nil
      (fun _ he => nomatch he)
    simpa using he
  by_cases hl : 2 ≤ es.length
  · let vertices := p :: es.map Prod.snd
    have hs : 3 ≤ vertices.length := by simp [vertices]; omega
    have hc : vertices.toFinset.card = vertices.length :=
      List.toFinset_card_of_nodup h.chain.vertex_order.nodup
    have hp := hpos vertices.toFinset (position_of_ccw h.chain.vertex_ccw hs)
    have hb := polygon_size_le P hx hU vertices.toFinset hp (by omega)
    have he : vertices.length = es.length + 1 := by simp [vertices]
    omega
  · omega

private theorem feasible_trail (P : Input n) (p q : Fin n) (middle : List (Fin n))
    (hx : XSorted P (p :: middle ++ [q])) (hc : CCW P (p :: middle ++ [q])) :
    Feasible P Finset.univ p ⊥ q (trail p (middle ++ [q])) := by
  refine ⟨⟨by simpa using trail_path p (middle ++ [q]), xSorted_trail hx, ?_⟩,
    Finset.mem_univ _, fun _ _ => Finset.mem_univ _, ?_⟩
  · exact (trail_of_ccw hx hc).imp fun h => key_lt_key.mpr h
  · intro e _
    exact WithBot.bot_lt_coe _

def join (p q : Fin n) (lower upper : List (Edge n)) : List (Fin n) :=
  (p :: (lower.map Prod.snd).dropLast ++ [q]) ++ (upper.map Prod.snd).dropLast.reverse

private theorem join_leftmost {P : Input n} {p q : Fin n} {lower upper : List (Fin n)}
    (h : StrictChains P p q lower upper) {z : Fin n} (hz : z ∈ (p :: lower ++ [q]) ++ upper.reverse)
    (hne : z ≠ p) : (P.pt p).1 < (P.pt z).1 := by
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact (hne rfl).elim
    · exact (List.pairwise_cons.mp h.lowerSorted).1 z hz
  · exact (h.upperSorted.interior (List.mem_reverse.mp hz)).1

theorem join_sound (P : Input n) (mark : Mark n) (q : Fin n) (hne : q ≠ mark.point)
    {lower upper : List (Edge n)}
    (hL : Feasible (mark.frame P) Finset.univ mark.point ⊥ q lower)
    (hR : Feasible (reflected (mark.frame P)) Finset.univ mark.point ⊥ q upper)
    (hsize : 3 ≤ lower.length + upper.length) :
    let vertices := join mark.point q lower upper
    vertices.length = lower.length + upper.length ∧ vertices.Nodup ∧ CCW P vertices ∧
      mark.Accepts P vertices.toFinset := by
  have hnL : lower ≠ [] := by
    rintro rfl
    exact hne (Scan.Path.nil_iff.mp hL.chain.path)
  have hnR : upper ≠ [] := by
    rintro rfl
    exact hne (Scan.Path.nil_iff.mp hR.chain.path)
  obtain ⟨ls, rfl⟩ := path_middle hL.chain.path hnL
  obtain ⟨us, rfl⟩ := path_middle hR.chain.path hnR
  have hch : StrictChains (mark.frame P) mark.point q ls us := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [trail_destinations, List.cons_append] using hL.chain.vertex_order
    · change XSorted (reflected (mark.frame P)) (mark.point :: (us ++ [q]))
      simpa only [trail_destinations] using hR.chain.vertex_order
    · simpa only [trail_destinations, List.cons_append] using hL.chain.vertex_ccw
    · exact (reflected_ccw_iff _ _).mp (by
        simpa only [trail_destinations, List.cons_append] using hR.chain.vertex_ccw)
  have he : join mark.point q (trail mark.point (ls ++ [q])) (trail mark.point (us ++ [q])) =
      (mark.point :: ls ++ [q]) ++ us.reverse := by simp [join]
  dsimp only
  rw [he]
  have hl : ((mark.point :: ls ++ [q]) ++ us.reverse).length =
      (trail mark.point (ls ++ [q])).length + (trail mark.point (us ++ [q])).length := by
    simp [List.length_append]
    omega
  refine ⟨hl, hch.nodup_join, (frame_ccw_iff P mark _).mp hch.ccw_join,
    (frame_position_iff P mark _).mp (hch.position_join (hl ▸ hsize)), by simp, ?_⟩
  exact fun z hz hne => join_leftmost hch (List.mem_toFinset.mp hz) hne

theorem accepts_pair (P : Input n) (mark : Mark n)
    (hx : Function.Injective fun i => (P.pt i).1) (hvalid : mark.Valid P)
    (s : Finset (Fin n)) (hs : mark.Accepts P s) (hsize : 3 ≤ s.card) :
    ∃ q ≠ mark.point, ∃ lower upper : List (Edge n),
      Feasible (mark.frame P) Finset.univ mark.point ⊥ q lower ∧
      Feasible (reflected (mark.frame P)) Finset.univ mark.point ⊥ q upper ∧
      lower.length + upper.length = s.card := by
  obtain ⟨hpos, hp, hleft⟩ := hs
  obtain ⟨p, q, ls, us, hch, hset⟩ := position_split_chains (mark.frame P) s
    (frame_x_injective P mark hx hvalid) ((frame_position_iff P mark s).mpr hpos) (by omega)
  have hpm : p = mark.point := by
    by_contra hne
    have hps : p ∈ s := by rw [← hset]; simp
    have hmp : mark.point ∈ (p :: ls ++ [q]) ++ us.reverse := by
      apply List.mem_toFinset.mp
      rwa [hset]
    exact (not_lt_of_gt (hleft p hps hne)) (join_leftmost hch hmp (Ne.symm hne))
  subst p
  have hq : q ≠ mark.point := fun he =>
    (hch.lowerSorted.endpoints.ne') (congrArg (fun i => ((mark.frame P).pt i).1) he)
  have hl : s.card = ((mark.point :: ls ++ [q]) ++ us.reverse).length := by
    rw [← hset, List.toFinset_card_of_nodup hch.nodup_join]
  refine ⟨q, hq, trail mark.point (ls ++ [q]), trail mark.point (us ++ [q]),
    feasible_trail _ _ _ _ hch.lowerSorted hch.lowerTurns,
    feasible_trail _ _ _ _ hch.upperSorted ((reflected_ccw_iff _ _).mpr hch.upperTurns), ?_⟩
  rw [hl]
  simp [List.length_append]
  omega

end ConvexLean.ShortMark
