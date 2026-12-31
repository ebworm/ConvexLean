import ConvexLean.Turns

namespace ConvexLean.PolygonArea

def det (a b : Point) : ℝ := a.1 * b.2 - a.2 * b.1

def pathDet (a : Point) : List Point → ℝ
  | [] => 0
  | b :: bs => det a b + pathDet b bs

def twiceSignedArea : List Point → ℝ
  | [] => 0
  | a :: as => pathDet a as + det (lastFrom a as) a

theorem det_antisymmetric (a b : Point) : det a b = -det b a := by unfold det; ring

theorem det_translate (p a b : Point) : det (a - p) (b - p) = det a b + det p a - det p b := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem pathDet_translate (p a : Point) (as : List Point) :
    pathDet (a - p) (as.map (· - p)) = pathDet a as + det p a - det p (lastFrom a as) := by
  induction as generalizing a with
  | nil => simp [pathDet, lastFrom]
  | cons b bs ih =>
    rw [List.map_cons, pathDet, pathDet, det_translate, ih]
    simp only [lastFrom]
    ring

/-- The shoelace sum equals the sum of the anchored fan determinants. -/
theorem twiceSignedArea_fan (p a : Point) (as : List Point) :
    twiceSignedArea (p :: a :: as) = pathDet (a - p) (as.map (· - p)) := by
  rw [twiceSignedArea, pathDet, lastFrom, pathDet_translate, det_antisymmetric (lastFrom a as) p]
  ring

theorem det_translate_eq_orient (p a b : Point) : det (a - p) (b - p) = orient p a b := rfl

end ConvexLean.PolygonArea
