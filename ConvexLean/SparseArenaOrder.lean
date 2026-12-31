import ConvexLean.SparseArenaInjective

/-! The pre-bucket arena list is already sorted inside each phase. -/
namespace ConvexLean.CutSchedule.SparseCutRuns

open DyadicCuts

private def LocalOrder {H : ℕ} (n : ℕ) (a b : Node H) : Prop :=
  a ≠ b ∧ (phase n a = phase n b → subrank a ≤ subrank b)

private theorem localNode_cases {H v : ℕ} {ports : Lists H} {a : Node H}
    (h : a ∈ localNodes ports v) : a = .initial v ∨
      (∃ p ∈ ports.inputs v, a = .arrived v (AtVertex.port p)) ∨
      ∃ j, j < (ports.outputs v).length ∧ a = .choice v j := by
  simp only [localNodes,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at h
  rcases h with (h | ⟨p,hp,h⟩) | ⟨j,hj,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨p,hp,h.symm⟩)
  · exact Or.inr (Or.inr ⟨j,hj,h.symm⟩)

private theorem localNode_phase {H n v : ℕ} {ports : Lists H} {a : Node H}
    (h : a ∈ localNodes ports v) : phase n a = 2*v+1 := by
  rcases localNode_cases h with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

private theorem auxNode_cases {H : ℕ} {r : Result H} {a : Node H}
    (h : a ∈ auxNodes r) : ∃ j, a = .auxiliary ⟨r.cut,j⟩ := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact ⟨j,rfl⟩

private theorem auxNode_phase {H n : ℕ} {r : Result H} {a : Node H}
    (h : a ∈ auxNodes r) : phase n a = 2*midpoint r.cut := by
  obtain ⟨_,rfl⟩ := auxNode_cases h
  change 2*(base r.cut+side r.cut) = 2*midpoint r.cut
  rfl

private theorem localNodes_order {H : ℕ} (n : ℕ) (ports : Lists H) (v : ℕ)
    (hIn : ((ports.inputs v).map AtVertex.port).Nodup) :
    (localNodes ports v).Pairwise (LocalOrder n) := by
  rw [localNodes,List.append_assoc,List.pairwise_append,List.pairwise_append]
  refine ⟨by simp,⟨?_,?_,?_⟩,?_⟩
  · rw [show (ports.inputs v).map (fun p => Node.arrived v p.port) =
        ((ports.inputs v).map AtVertex.port).map (Node.arrived v) from List.map_map.symm,List.pairwise_map]
    apply hIn.imp
    intro p q hpq
    exact ⟨fun h => hpq (Node.arrived.inj h).2,fun _ => le_rfl⟩
  · rw [List.pairwise_map]
    apply List.pairwise_lt_range.imp
    intro i j hij
    exact ⟨fun h => hij.ne (Node.choice.inj h).2,fun _ => by simpa [subrank] using hij.le⟩
  · intro a ha b hb
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨by simp,fun _ => by simp only [subrank]; omega⟩
  · intro a ha b hb
    simp only [List.mem_singleton] at ha
    subst a
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨by simp,fun _ => by simp [subrank]⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨by simp,fun _ => by simp [subrank]⟩

private theorem auxNodes_order {H : ℕ} (n : ℕ) (r : Result H) :
    (auxNodes r).Pairwise (LocalOrder n) := by
  rw [auxNodes,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j hij
  exact ⟨fun he => hij.ne (congrArg Port.id (Node.auxiliary.inj he)),fun _ => hij.le⟩

private theorem phase_relation {H n : ℕ} {a b : Node H}
    (h : phase n a ≠ phase n b) : LocalOrder n a b :=
  ⟨fun he => h (congrArg (phase n) he),fun he => (h he).elim⟩

private theorem auxBlocks_order {H : ℕ} (n : ℕ) (runs : List (Result H))
    (hCuts : runs.Pairwise (fun a b => a.cut ≠ b.cut)) :
    (runs.flatMap auxNodes).Pairwise (LocalOrder n) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun r _ => auxNodes_order n r,hCuts.imp ?_⟩
  intro r s hrs a ha b hb
  apply phase_relation
  rw [auxNode_phase ha,auxNode_phase hb]
  intro he
  exact hrs (midpoint_injective (by omega))

private theorem localBlocks_order {H : ℕ} (n : ℕ) (ports : Lists H)
    (hIn : ∀ v < n, ((ports.inputs v).map AtVertex.port).Nodup) :
    ((List.range n).flatMap (localNodes ports)).Pairwise (LocalOrder n) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun v hv => localNodes_order n ports v (hIn v (List.mem_range.mp hv)),?_⟩
  apply List.pairwise_lt_range.imp
  intro v w hvw a ha b hb
  apply phase_relation
  rw [localNode_phase ha,localNode_phase hb]
  omega

private theorem arena_order {H : ℕ} (n : ℕ) (q : SparseLiveAssembly.Prepared H)
    (hCuts : q.runs.Pairwise (fun a b => a.cut ≠ b.cut))
    (hIn : ∀ v < n, ((q.ports.inputs v).map AtVertex.port).Nodup) :
    (arenaNodes n q).Pairwise (LocalOrder n) := by
  rw [arenaNodes,List.append_assoc,List.pairwise_append,List.pairwise_append]
  refine ⟨?_,⟨auxBlocks_order n _ hCuts,localBlocks_order n _ hIn,?_⟩,?_⟩
  · simp [LocalOrder,subrank]
  · intro a ha b hb
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
    apply phase_relation
    rw [auxNode_phase hr,localNode_phase hv]
    omega
  · intro a ha b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,rfl⟩ := auxNode_cases hr
      rcases ha with rfl | rfl <;> exact ⟨by simp,fun _ => Nat.zero_le _⟩
    · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hb
      rcases localNode_cases hv with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
        rcases ha with rfl | rfl <;> exact ⟨by simp,fun _ => Nat.zero_le _⟩

variable {n H : ℕ} {G : OrderedGraph (Fin n)} {F : CutFamily G H} {hPad : n ≤ 2^H}
variable (hG : ∀ i y x, (F.arrays i).g y = some x → x < (F.arrays i).side)
variable (fallback : Fin n) (test : Fin n → Fin n → Bool)

private theorem run_distinct {M : ℕ} (tables : CutIndex M → Arrays)
    {cuts : List (CutIndex M)} (h : cuts.Nodup) :
    (run tables cuts).out.Pairwise (fun a b => a.cut ≠ b.cut) := by
  induction cuts with
  | nil => exact .nil
  | cons i is ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih h.of_cons⟩
    intro r hr he
    change i = r.cut at he
    exact (List.nodup_cons.mp h).1 (he.symm ▸ (run_mem tables |>.mp hr).1)

private theorem live_input_nodup
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry)
    {v : ℕ} (hv : v < n) :
    (((SparseLiveAssembly.prepare F hG fallback test).out.ports.inputs v).map AtVertex.port).Nodup := by
  have hRel := (SparseCutOrder.prepare_in_order F.arrays F.side_eq hG hv).sublist (layout.inputs ⟨v,hv⟩)
  rw [List.Nodup,List.pairwise_map]
  apply hRel.imp_of_mem
  intro p q hp hq hEarlier he
  have hpq := (live_inputs_port hG fallback test layout hv hv hp hq he).2
  subst q
  rcases hEarlier with h | ⟨_,h⟩ <;> exact (lt_irrefl _ h)

theorem arena_orderedWithin
    (layout : Layout F hPad (SparseLiveAssembly.prepare F hG fallback test).out.ports (SparseLiveAssembly.prepare F hG fallback test).out.entry) :
    let q := (SparseLiveAssembly.prepare F hG fallback test).out
    (arenaNodes n q).Nodup ∧ (arenaNodes n q).Pairwise
      (fun a b => phase n a = phase n b → arenaRank n q a ≤ arenaRank n q b) := by
  intro q
  have hh := arena_order n q (run_distinct F.arrays (VisibleHierarchy.cutList_nodup H))
    (fun _ hv => live_input_nodup hG fallback test layout hv)
  exact ⟨hh.imp And.left,hh.imp (fun h he => by simp only [arenaRank,he,Nat.add_le_add_iff_left]; exact h.2 he)⟩

end ConvexLean.CutSchedule.SparseCutRuns
