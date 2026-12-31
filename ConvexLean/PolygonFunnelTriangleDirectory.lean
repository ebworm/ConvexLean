import ConvexLean.PolygonFunnelRawAdjacency

/-! Build a directed triangle directory by storing both ends of every raw
dual link. -/

namespace ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal

open Cost (Counted)

noncomputable section

variable {n faces : ℕ}

/-- Vertices of each triangle in cyclic order, with each side identified
by the index of its opposite vertex. -/
abbrev RawTriangles (n faces : ℕ) := Vector (Vector (Fin n) 3) faces

def RawTriangles.occurrence (triangles : RawTriangles n faces) (entry : Entry faces) :
    EdgeOccurrence n faces :=
  let vertices := triangles.get entry.face
  let next := finRotate 3 entry.incoming
  ⟨entry,vertices.get next,vertices.get (finRotate 3 next)⟩

private def rowsFor (triangles : RawTriangles n faces) :
    List (Fin faces) → Counted (List (EdgeOccurrence n faces))
  | [] => ⟨[],8⟩
  | face :: rest =>
    let tail := rowsFor triangles rest
    ⟨triangles.occurrence ⟨face,0⟩ :: triangles.occurrence ⟨face,1⟩ ::
      triangles.occurrence ⟨face,2⟩ :: tail.out,tail.steps+48⟩

def RawTriangles.occurrences (triangles : RawTriangles n faces) :=
  rowsFor triangles (List.finRange faces)

private theorem rowsFor_verified (triangles : RawTriangles n faces) (xs : List (Fin faces)) :
    (rowsFor triangles xs).out.length = 3*xs.length ∧
      (rowsFor triangles xs).steps ≤ 48*xs.length+8 := by
  induction xs with
  | nil => simp [rowsFor]
  | cons face rest ih =>
    constructor
    · simp only [rowsFor,List.length_cons,ih.1]
      omega
    · simp only [rowsFor,List.length_cons]
      have := ih.2
      omega

theorem RawTriangles.occurrences_verified (triangles : RawTriangles n faces) :
    triangles.occurrences.out.length = 3*faces ∧ triangles.occurrences.steps ≤ 48*faces+8 := by
  simpa only [RawTriangles.occurrences,List.length_finRange] using rowsFor_verified triangles (List.finRange faces)

private theorem rowsFor_out (triangles : RawTriangles n faces) (xs : List (Fin faces)) :
    (rowsFor triangles xs).out =
      xs.flatMap fun face => (List.finRange 3).map fun k => triangles.occurrence ⟨face,k⟩ := by
  have hSmall : List.finRange 3 = [(0 : Fin 3),1,2] := by decide
  induction xs with
  | nil => rfl
  | cons face rest ih => simp [rowsFor,hSmall,ih]

theorem RawTriangles.mem_occurrences (triangles : RawTriangles n faces) (edge : EdgeOccurrence n faces) :
    edge ∈ triangles.occurrences.out ↔ ∃ entry, edge = triangles.occurrence entry := by
  rw [RawTriangles.occurrences,rowsFor_out,List.mem_flatMap]
  constructor
  · rintro ⟨face,_,h⟩
    obtain ⟨k,_,he⟩ := List.mem_map.mp h
    exact ⟨⟨face,k⟩,he.symm⟩
  · rintro ⟨⟨face,k⟩,rfl⟩
    exact ⟨face,List.mem_finRange _,List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩⟩

theorem RawTriangles.occurrences_nodup (triangles : RawTriangles n faces) : triangles.occurrences.out.Nodup := by
  rw [RawTriangles.occurrences,rowsFor_out,List.nodup_flatMap]
  constructor
  · intro face _
    apply (List.nodup_finRange 3).map
    intro a b h
    exact congrArg (fun e : EdgeOccurrence n faces => e.entry.incoming) h
  · apply (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange faces)).imp
    intro a b hNe e he hf
    obtain ⟨s,_,hS⟩ := List.mem_map.mp he
    obtain ⟨t,_,hT⟩ := List.mem_map.mp hf
    exact hNe (congrArg (fun e : EdgeOccurrence n faces => e.entry.face) (hS.trans hT.symm))

/-- A directed entry has a unique position in the flat neighbor array. -/
def Entry.address (entry : Entry faces) : Fin (3*faces) :=
  ⟨3*entry.face.val+entry.incoming.val,by have := entry.face.isLt; have := entry.incoming.isLt; omega⟩

theorem Entry.address_injective : Function.Injective (Entry.address (faces := faces)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have hEq := congrArg Fin.val h
  change 3*i.val+j.val = 3*k.val+l.val at hEq
  have hFace : i = k := Fin.ext (by have := j.isLt; have := l.isLt; omega)
  have hSide : j = l := Fin.ext (by have := j.isLt; have := l.isLt; omega)
  subst k
  subst l
  rfl

abbrev LinkTable (faces : ℕ) := Vector (Option (Entry faces)) (3*faces)

/-- Write each pair in both directions. -/
def writeDualLinks : List (EdgeOccurrence n faces × EdgeOccurrence n faces) →
    LinkTable faces → Counted (LinkTable faces)
  | [], links => ⟨links,8⟩
  | (a,b) :: rest, links =>
    let withA := links.set a.entry.address.val (some b.entry) a.entry.address.isLt
    let withBoth := withA.set b.entry.address.val (some a.entry) b.entry.address.isLt
    let tail := writeDualLinks rest withBoth
    ⟨tail.out,tail.steps+24⟩

theorem writeDualLinks_steps (xs : List (EdgeOccurrence n faces × EdgeOccurrence n faces))
    (links : LinkTable faces) : (writeDualLinks xs links).steps ≤ 24*xs.length+8 := by
  induction xs generalizing links with
  | nil => simp [writeDualLinks]
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    have hCost := ih ((links.set a.entry.address.val (some b.entry) a.entry.address.isLt).set
      b.entry.address.val (some a.entry) b.entry.address.isLt)
    simp only [writeDualLinks,List.length_cons]
    omega

/-- Read the opposite vertex and the neighbors through the left and right
funnels of an entering directed edge. -/
def directoryFromLinks (triangles : RawTriangles n faces) (links : LinkTable faces) :
    Counted (Directory n faces) :=
  ⟨Vector.ofFn fun face => Vector.ofFn fun incoming =>
    let next := finRotate 3 incoming
    let previous := finRotate 3 next
    ⟨(triangles.get face).get incoming,
      links.get (Entry.address ⟨face,previous⟩),
      links.get (Entry.address ⟨face,next⟩)⟩,72*faces+8⟩

theorem find_directoryFromLinks (triangles : RawTriangles n faces) (links : LinkTable faces)
    (entry : Entry faces) :
    let result := (directoryFromLinks triangles links).out.find entry
    result.opposite = (triangles.get entry.face).get entry.incoming ∧
      result.left = links.get (Entry.address ⟨entry.face,finRotate 3 (finRotate 3 entry.incoming)⟩) ∧
      result.right = links.get (Entry.address ⟨entry.face,finRotate 3 entry.incoming⟩) := by
  simp [directoryFromLinks,Directory.find,Vector.get,Fin.cast_eq_self]
  <;> exact ⟨rfl,rfl,rfl⟩

/-- Build the raw geometric adjacency data and encode the three directed
rows of each triangle. -/
def buildDirectory (triangles : RawTriangles n faces) : Counted (Directory n faces) :=
  let edges := triangles.occurrences
  let pairs := dualLinks edges.out
  let neighbors := writeDualLinks pairs.out (Vector.replicate (3*faces) none)
  let complete := directoryFromLinks triangles neighbors.out
  ⟨complete.out,edges.steps+pairs.steps+neighbors.steps+complete.steps+3*faces+16⟩

/-- The measured directory build includes every face edge record, the
signature sort, both writes per link and all directed-row materialization. -/
theorem buildDirectory_steps (triangles : RawTriangles n faces) :
    (buildDirectory triangles).steps ≤ 110*((3*faces).log2+2)*max 1 (3*faces)+267*faces+56 := by
  obtain ⟨hLength,hRows⟩ := triangles.occurrences_verified
  have hPairCost := dualLinks_steps_log triangles.occurrences.out
  have hNumPairs := dualLinks_length_le triangles.occurrences.out
  have hWrites := writeDualLinks_steps (dualLinks triangles.occurrences.out).out (Vector.replicate (3*faces) none)
  rw [hLength] at hPairCost hNumPairs
  simp only [buildDirectory,directoryFromLinks]
  omega

end

end ConvexLean.PolygonVisibility.ParentJournal.FunnelTraversal
