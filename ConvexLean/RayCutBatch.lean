import ConvexLean.RayCutPlan

/-! Read the first-across array with a measured batch of active ray jobs. -/

namespace ConvexLean.RaySearch

open RayLayout (padded)
open RayPreprocess (Directory)
open Cost (Counted)

variable {V : Type*} [LinearOrder V]

structure Job (V : Type*) where
  origin : V
  contact : V

noncomputable def Job.ray (J : Job V) (T : Terrain V) : Ray :=
  through (T.pt J.origin) (T.pt J.contact)

noncomputable def Job.answer (J : Job V) (T : Terrain V) (cut : OrderedGraph.Cut V) : V := by
  classical
  exact if h : ∃ v : V, T.visibilityGraph.firstAcross cut J.origin = (v : WithTop V) then h.choose else J.origin

theorem Job.correct (J : Job V) (T : Terrain V) (cut : OrderedGraph.Cut V)
    (h : (CutChoice.fire J.contact).Valid T cut J.origin) :
    FirstIn cut.right (fun v => (J.ray T).Hits (T.pt v)) (J.answer T cut) ∧
      T.visibilityGraph.firstAcross cut J.origin = (J.answer T cut : WithTop V) := by
  classical
  obtain ⟨_, v, hv, he⟩ := h
  have hSome : ∃ v : V, T.visibilityGraph.firstAcross cut J.origin = (v : WithTop V) := ⟨v, he⟩
  have hEq : J.answer T cut = v := by
    unfold Job.answer
    rw [dite_eq_left hSome]
    simpa using hSome.choose_spec.symm.trans he
  exact ⟨hEq.symm ▸ hv, hEq.symm ▸ he⟩

noncomputable def runCutBatch {T : Terrain V} (atSlot : ℕ → Option V) (d k base : ℕ)
    (dir : Directory T (padded atSlot base (d + k))) (jobs : List (Job V)) : Counted (Option (List V)) :=
  let built := RayPreprocess.runBatch atSlot d k base dir (jobs.map (fun J => J.ray T))
  ⟨built.out, built.steps + 28 * jobs.length + 4⟩

theorem runCutBatch_verified {T : Terrain V} (atSlot : ℕ → Option V)
    (hSlot : ∀ {i j u v}, i < j → atSlot i = some u → atSlot j = some v → u < v)
    (base d k : ℕ) (dir : Directory T (padded atSlot base (d + k))) (cut : OrderedGraph.Cut V)
    (hRight : (padded atSlot base (d + k)).vertices = cut.right)
    (jobs : List (Job V)) (hNonempty : 0 < jobs.length) (hSize : jobs.length ≤ 2 ^ (d + k))
    (hK : k = jobs.length.log2)
    (hJobs : ∀ J ∈ jobs, (CutChoice.fire J.contact).Valid T cut J.origin)
    (hMono : (jobs.map (fun J => T.visibilityGraph.firstAcross cut J.origin)).Pairwise (· ≤ ·)) :
    (runCutBatch atSlot d k base dir jobs).out = some (jobs.map (fun J => J.answer T cut)) ∧
      (runCutBatch atSlot d k base dir jobs).steps ≤
        208 * (jobs.length * (1 + (2 ^ (d + k) / jobs.length).log2)) + 4 := by
  let rays := jobs.map (fun J => J.ray T)
  let answers := jobs.map (fun J => J.answer T cut)
  have hForall (qs : List (Job V)) (hAll : ∀ J ∈ qs, (CutChoice.fire J.contact).Valid T cut J.origin) :
      List.Forall₂ (fun r v => FirstIn cut.right (fun z => r.Hits (T.pt z)) v)
        (qs.map (fun J => J.ray T)) (qs.map (fun J => J.answer T cut)) := by
    induction qs with
    | nil => exact List.Forall₂.nil
    | cons J Js ih =>
      exact List.Forall₂.cons (J.correct T cut (hAll J List.mem_cons_self)).1
        (ih fun K hK => hAll K (List.mem_cons_of_mem _ hK))
  have hFirst : List.Forall₂ (fun r v => FirstIn (padded atSlot base (d + k)).vertices
      (fun z => r.Hits (T.pt z)) v) rays answers := by
    rw [hRight]
    exact hForall jobs hJobs
  have hAnswerOrder : answers.Pairwise (· ≤ ·) := by
    unfold answers
    rw [List.pairwise_map] at hMono ⊢
    apply List.Pairwise.imp_of_mem _ hMono
    intro a b ha hb h
    rw [(a.correct T cut (hJobs a ha)).2, (b.correct T cut (hJobs b hb)).2] at h
    exact WithTop.coe_le_coe.mp h
  have hLen : rays.length = jobs.length := List.length_map ..
  obtain ⟨hOut, hCost⟩ := RayPreprocess.runBatch_correct_and_steps atSlot hSlot base d k dir
    (hLen.symm ▸ hNonempty) (hLen.symm ▸ hSize) (by rwa [hLen]) hFirst hAnswerOrder
  refine ⟨hOut, ?_⟩
  rw [hLen] at hCost
  have hLess : jobs.length ≤ jobs.length * (1 + (2 ^ (d + k) / jobs.length).log2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  change (RayPreprocess.runBatch atSlot d k base dir rays).steps + 28 * jobs.length + 4 ≤ _
  omega

end ConvexLean.RaySearch
