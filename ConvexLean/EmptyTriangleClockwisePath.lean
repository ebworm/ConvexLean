import ConvexLean.EmptyTriangleClockwiseIndex

namespace ConvexLean.EmptyTriangleClockwiseIndex

variable {n : Nat}

inductive Shape (n : Nat) where
  | dummy
  | leaf (line : Fin n)
  | fork (line : Fin n) (upper lower : Shape n)

def Shape.weightTree (position : Fin n → Nat) : Shape n → EmptyTriangleClockwiseWeight.Tree
  | .dummy => .leaf n
  | .leaf i => .leaf (position i)
  | .fork _ upper lower => .fork (upper.weightTree position) (lower.weightTree position)

def Shape.upperDepth : Shape n → Nat
  | .dummy | .leaf _ => 0
  | .fork _ upper _ => upper.upperDepth+1

/-- Besides the indexed tree shape, each edge carries the line on which
    the edge lies. The dummy branch denotes positive infinity. -/
inductive At (t : Index n) : Edge n → Option (Fin n) → Shape n → Prop where
  | dummy {edge} : t.child edge = .dummy → At t edge none .dummy
  | leaf {edge i} : t.child edge = .leaf i → At t edge (some i) (.leaf i)
  | fork {edge i line upper lower} : t.child edge = .joint i → (t.joints.get i).stop = line →
      At t (.upper i) (some i) upper → At t (.lower i) line lower → At t edge line (.fork i upper lower)

inductive UpperCut : Shape n → Shape n → Nat → Prop where
  | here {target} : UpperCut target target 0
  | higher {i upper lower target depth} : UpperCut upper target depth → UpperCut (.fork i upper lower) target (depth+1)

theorem UpperCut.weightPath {source target : Shape n} {depth : Nat} (h : UpperCut source target depth)
    (position : Fin n → Nat) :
    ∃ path : EmptyTriangleClockwiseWeight.UpperPath,
      source.weightTree position = path.plug (target.weightTree position) ∧ path.length = depth := by
  induction h with
  | here => exact ⟨.edge,rfl,rfl⟩
  | higher h ih =>
    rename_i i upper lower target depth
    obtain ⟨path,hFrom,hLen⟩ := ih
    exact ⟨.vertex path (lower.weightTree position),by simp [Shape.weightTree,EmptyTriangleClockwiseWeight.UpperPath.plug,hFrom],
      by simp [EmptyTriangleClockwiseWeight.UpperPath.length,hLen]⟩

open EmptyTriangleDualSweep (Lines)

theorem descend_hit_path {L : Lines n} {t : Index n} {a : Fin n} {fuel : Nat}
    {edge : Edge n} {line : Option (Fin n)} {shape : Shape n} {hit : Hit n}
    (hShape : At t edge line shape) (hHit : (descend L t a fuel edge line).out = some hit) :
    ∃ target depth, UpperCut shape target depth ∧ At t hit.edge hit.stop target ∧
      (descend L t a fuel edge line).steps ≤ 24*(depth+1) ∧ depth < fuel := by
  induction fuel generalizing edge line shape with
  | zero => simp [descend] at hHit
  | succ fuel ih =>
    cases hShape with
    | dummy hChild =>
      have he : hit = ⟨edge,none⟩ := by simpa [descend,hChild,reaches] using hHit.symm
      subst hit
      exact ⟨.dummy,0,.here,.dummy hChild,by simp [descend,hChild,reaches],by omega⟩
    | leaf hChild =>
      rename_i i
      by_cases hx : L.slope a < L.slope i
      · have he : hit = ⟨edge,some i⟩ := by simpa [descend,hChild,reaches,hx] using hHit.symm
        subst hit
        exact ⟨.leaf i,0,.here,.leaf hChild,by simp [descend,hChild,reaches,hx],by omega⟩
      · simp [descend,hChild,reaches,hx] at hHit
    | fork hChild hStop hUpper hLower =>
      rename_i joint upper lower
      by_cases hHere : reaches L a (.joint joint) line = true
      · have he : hit = ⟨edge,line⟩ := by simpa [descend,hChild,hHere] using hHit.symm
        subst hit
        exact ⟨.fork joint upper lower,0,.here,.fork hChild hStop hUpper hLower,
          by simp [descend,hChild,hHere],by omega⟩
      · have hNext : (descend L t a fuel (.upper joint) (some joint)).out = some hit := by
          simpa [descend,hChild,hHere] using hHit
        obtain ⟨target,depth,hCut,hTarget,hWork,hFuel⟩ := ih hUpper hNext
        exact ⟨target,depth+1,.higher hCut,hTarget,by simp [descend,hChild,hHere]; omega,by omega⟩

open EmptyTriangleClockwiseWeight (Context UpperPath clockwise_update_charge)

/-- A successful indexed search supplies the exact descending path needed
    by the edge-weight charge. The contexts identify the unchanged parts
    of the represented tree on either side of the turning point. -/
theorem update_rate_of_shape {L : Lines n} {t : Index n} {a b : Fin n} {hit : Hit n}
    (source : Shape n) (position : Fin n → Nat) (i : Nat)
    (hShape : At (t.removeReady a b) (.lower b) ((t.removeReady a b).joints.get b).stop source)
    (hFirst : (source.weightTree position).top = i+2)
    (hHit : (descend L (t.removeReady a b) a (n+1) (.lower b) ((t.removeReady a b).joints.get b).stop).out = some hit) :
    ∃ (target : Shape n) (path : UpperPath),
      source.weightTree position = path.plug (target.weightTree position) ∧
      At (t.removeReady a b) hit.edge hit.stop target ∧
      ∀ outside remove : Context,
        (update L t a b).steps+24*(outside.plug (.fork (remove.plug (.leaf i))
          (path.plug (.fork (.leaf (i+1)) (target.weightTree position))))).weight ≤
        24*(outside.plug (.fork (remove.plug (.fork (.leaf i) (.leaf (i+1))))
          (source.weightTree position))).weight+112 := by
  obtain ⟨target,depth,hCut,hTarget,hWork,_⟩ := descend_hit_path hShape hHit
  obtain ⟨path,hSource,hLength⟩ := hCut.weightPath position
  refine ⟨target,path,hSource,hTarget,fun outside remove => ?_⟩
  have hTop : (target.weightTree position).top = i+2 := by
    simpa only [hSource,UpperPath.top_plug] using hFirst
  have hCharge := clockwise_update_charge outside remove path i (depth+1) (target.weightTree position) hTop
    (by rw [hLength])
  rw [hSource]
  change (descend L (t.removeReady a b) a (n+1) (.lower b)
    ((t.removeReady a b).joints.get b).stop).steps+64+_ ≤ _
  omega

end ConvexLean.EmptyTriangleClockwiseIndex
