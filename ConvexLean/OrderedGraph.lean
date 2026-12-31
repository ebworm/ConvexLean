import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Pairwise

/-! The order-sensitive graph facts used in Section 3. Each edge is stored
from its earlier endpoint to its later endpoint. -/

namespace ConvexLean

open scoped List

structure OrderedGraph (V : Type*) [LinearOrder V] where
  edge : V → V → Prop
  edge_lt : ∀ {a b}, edge a b → a < b

namespace OrderedGraph

variable {V : Type*} [LinearOrder V] (G : OrderedGraph V)

def Capped : Prop :=
  ∀ ⦃a b c d : V⦄, a < b → b < c → c < d → G.edge a c → G.edge b d → G.edge a d

/-- Cliques spelled in increasing order, including the empty word. -/
def Clique (word : List V) : Prop := word.Pairwise G.edge

def LocalClique : List V → Prop
  | [] => True
  | [_] => True
  | [a, b] => G.edge a b
  | a :: b :: c :: rest => G.edge a b ∧ G.edge a c ∧ LocalClique (b :: c :: rest)

theorem Clique.increasing {G : OrderedGraph V} {word : List V} (h : G.Clique word) :
    word.Pairwise (· < ·) := h.imp G.edge_lt

theorem Clique.nodup {G : OrderedGraph V} {word : List V} (h : G.Clique word) : word.Nodup :=
  h.imp fun he => (G.edge_lt he).ne

/-- In a capped graph, checking pairs one and two positions apart is sufficient. -/
theorem localClique_iff_clique (hX : G.Capped) (word : List V) :
    G.LocalClique word ↔ G.Clique word := by
  induction word with
  | nil => simp [LocalClique, Clique]
  | cons a rest ih =>
    cases rest with
    | nil => simp [LocalClique, Clique]
    | cons b tail =>
      cases tail with
      | nil => simp [LocalClique, Clique]
      | cons c cs =>
        change (G.edge a b ∧ G.edge a c ∧ G.LocalClique (b :: c :: cs)) ↔
          (a :: b :: c :: cs).Pairwise G.edge
        rw [ih, List.pairwise_cons]
        constructor
        · rintro ⟨hab, hac, hlast⟩
          refine ⟨?_, hlast⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hab
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hac
          obtain ⟨hb, ht⟩ := List.pairwise_cons.mp hlast
          have hbc := hb c (by simp)
          have hcd := (List.pairwise_cons.mp ht).1 d hd
          exact hX (G.edge_lt hab) (G.edge_lt hbc) (G.edge_lt hcd) hac
            (hb d (List.mem_cons_of_mem c hd))
        · rintro ⟨hhead, hlast⟩
          exact ⟨hhead b (by simp), hhead c (by simp), hlast⟩

theorem clique_extension (hX : G.Capped) {pre : List V} {u v w : V}
    (hpre : G.Clique (pre ++ [u, v])) :
    G.Clique (pre ++ [u, v, w]) ↔ G.edge v w ∧ G.edge u w := by
  have hpair := List.pairwise_append.mp hpre
  have huv : G.edge u v := (List.pairwise_cons.mp hpair.2.1).1 v (by simp)
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := List.pairwise_cons.mp (List.pairwise_append.mp h).2.1
    exact ⟨(List.pairwise_cons.mp hv).1 w (by simp), hu w (by simp)⟩
  · rintro ⟨hvw, huw⟩
    apply List.pairwise_append.mpr
    refine ⟨hpair.1, by simp [List.pairwise_cons, huv, hvw, huw], ?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with hbu | hb
    · subst b
      exact hpair.2.2 a ha u (by simp)
    rcases List.mem_cons.mp hb with hbv | hb
    · subst b
      exact hpair.2.2 a ha v (by simp)
    have hbw : b = w := List.mem_singleton.mp hb
    subst b
    have hau := hpair.2.2 a ha u (by simp)
    exact hX (G.edge_lt hau) (G.edge_lt huv) (G.edge_lt hvw)
      (hpair.2.2 a ha v (by simp)) huw

/-- Ones in a predecessor row form a suffix of the successor list. -/
theorem row_suffix (hX : G.Capped) {x v y z : V}
    (hxv : G.edge x v) (hvy : G.edge v y) (hyz : y < z)
    (hvz : G.edge v z) (hxy : G.edge x y) : G.edge x z :=
  hX (G.edge_lt hxv) (G.edge_lt hvy) hyz hxy hvz

/-- Ones in a successor column form a prefix of the predecessor list. -/
theorem column_prefix (hX : G.Capped) {x z v y : V}
    (hxz : x < z) (hxv : G.edge x v) (hzv : G.edge z v)
    (hvy : G.edge v y) (hzy : G.edge z y) : G.edge x y :=
  hX hxz (G.edge_lt hzv) (G.edge_lt hvy) hxv hzy

end OrderedGraph
end ConvexLean
