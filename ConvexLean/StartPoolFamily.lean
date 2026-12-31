import ConvexLean.StartPass
import ConvexLean.FiniteHitting

/-! View the chain choices of one window as the occurrence-indexed family
    used in the packing theorem. Adjacency and incident-edge hits coincide
    because the chains visit vertices in strict horizontal order. -/
noncomputable section
namespace ConvexLean.StartWindows

open ChainReplacement (Edge Increasing Feasible key)
open CrossingBound (ChainFamily Incident)
open Directions (edgeSlope)

variable {n : Nat}

private theorem trail_source_mem {a : Fin n} {vs : List (Fin n)} {e : Edge n}
    (he : e ∈ trail a vs) : e.1 ∈ a :: vs := by
  induction vs generalizing a with
  | nil => simp [trail] at he
  | cons b bs ih =>
    rcases List.mem_cons.mp he with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hs)

private theorem trail_destination_mem {a : Fin n} {vs : List (Fin n)} {e : Edge n}
    (he : e ∈ trail a vs) : e.2 ∈ vs := by
  rw [← trail_destinations a vs]
  exact List.mem_map.mpr ⟨e, he, rfl⟩

private theorem starts_with_source {P : Input n} {a b : Fin n} {vs : List (Fin n)}
    (hx : XSorted P (a :: vs)) (he : (a, b) ∈ trail a vs) :
    ∃ post, trail a vs = (a, b) :: post := by
  cases vs with
  | nil => simp [trail] at he
  | cons c cs =>
    rcases List.mem_cons.mp he with h | hc
    · exact ⟨trail c cs, by rw [trail, h]⟩
    · have hm : a ∈ c :: cs := trail_source_mem hc
      exact ((List.pairwise_cons.mp hx).1 a hm).false.elim

private theorem trail_adjacent_of_incident {P : Input n} {a u p v : Fin n} {vs : List (Fin n)}
    (hs : XSorted P (a :: vs)) (h : Incident (trail a vs) u p v) :
    ∃ pre post, trail a vs = pre ++ (u, p) :: (p, v) :: post := by
  induction vs generalizing a with
  | nil => simp [Incident, trail] at h
  | cons c cs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp h.1 with he | he
    · have hu : u = a := (Prod.mk.inj he).1
      have hp : p = c := (Prod.mk.inj he).2
      subst u p
      rcases List.mem_cons.mp h.2 with hf | hf
      · have hac : (P.pt a).1 < (P.pt c).1 := ha c List.mem_cons_self
        exact (hac.ne (congrArg (fun z => (P.pt z).1) (Prod.mk.inj hf).1.symm)).elim
      · obtain ⟨post, hp⟩ := starts_with_source ht hf
        exact ⟨[], post, congrArg ((a, c) :: ·) hp⟩
    · rcases List.mem_cons.mp h.2 with hf | hf
      · have hp : p = a := (Prod.mk.inj hf).1
        have hv : v = c := (Prod.mk.inj hf).2
        subst p v
        have hm : a ∈ cs := trail_destination_mem he
        exact (ha a (List.mem_cons_of_mem _ hm)).false.elim
      · obtain ⟨pre, post, hp⟩ := ih ht ⟨he, hf⟩
        exact ⟨(a, c) :: pre, post, congrArg ((a, c) :: ·) hp⟩

theorem hitsInternal_iff_incident {P : Input n} {a b : Fin n} {es : List (Edge n)}
    (hInc : Increasing P a b es) (mark : Mark n) :
    HitsInternal P mark es ↔ ∃ u v, Incident es u mark.point v ∧
      edgeSlope P (u, mark.point) < mark.slope ∧ mark.slope < edgeSlope P (mark.point, v) := by
  constructor
  · rintro ⟨_, pre, ⟨u, p⟩, ⟨q, v⟩, post, he, _, hp, hq, hlo, hhi⟩
    change p = mark.point at hp
    change q = mark.point at hq
    subst p q
    exact ⟨u, v, ⟨by simp [he], by simp [he]⟩, by simpa [key] using hlo, by simpa [key] using hhi⟩
  · rintro ⟨u, v, h, hlo, hhi⟩
    obtain ⟨hEdges, _⟩ := path_trail hInc.path
    have hTrail := hEdges.symm ▸ h
    obtain ⟨pre, post, hAdj⟩ := trail_adjacent_of_incident hInc.vertex_order hTrail
    exact ⟨pre.length + 1, pre, (u, mark.point), (mark.point, v), post, hEdges.symm.trans hAdj, rfl,
      rfl, rfl, by simpa [key] using hlo, by simpa [key] using hhi⟩

theorem roundPool_sound {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (current : List (Mark n)) {occ : RoundChoice n}
    (h : occ ∈ (roundPool P width t hWidth current).out) :
    occ.source ∈ current ∧ occ.chosen.edges.length = t ∧ Feasible P (window Fin.val width occ.source.point)
      occ.source.point occ.source.slope occ.chosen.endpoint occ.chosen.edges := by
  obtain ⟨hSource, hChoice⟩ := (roundPool_mem P width t hWidth current occ).mp h
  exact ⟨hSource, localPool_sound hx hWidth hChoice⟩

def roundFamily {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (current : List (Mark n)) :
    ChainFamily P (roundPool P width t hWidth current).out.length where
  first i := (roundPool P width t hWidth current).out[i.val].source.point
  last i := (roundPool P width t hWidth current).out[i.val].chosen.endpoint
  edges i := (roundPool P width t hWidth current).out[i.val].chosen.edges
  increasing i := (roundPool_sound hx width t hWidth current (List.getElem_mem i.isLt)).2.2.chain

theorem roundFamily_length {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (current : List (Mark n))
    (i : Fin (roundPool P width t hWidth current).out.length) :
    ((roundFamily hx width t hWidth current).edges i).length = t :=
  (roundPool_sound hx width t hWidth current (List.getElem_mem i.isLt)).2.1

theorem roundFamily_hits {P : Input n} (hx : Function.Injective fun i => (P.pt i).1)
    (width t : Nat) (hWidth : 0 < width) (current : List (Mark n)) (mark : Mark n)
    (i : Fin (roundPool P width t hWidth current).out.length) :
    (roundFamily hx width t hWidth current).Hit i mark.point mark.slope ↔
      i ∈ occurrenceHits P (roundPool P width t hWidth current).out mark := by
  rw [mem_occurrenceHits]
  exact (hitsInternal_iff_incident ((roundFamily hx width t hWidth current).increasing i) mark).symm

end ConvexLean.StartWindows
