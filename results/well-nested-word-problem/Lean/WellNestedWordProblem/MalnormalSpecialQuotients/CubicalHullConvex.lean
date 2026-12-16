import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalHullOrbits

/-! The halfspace hull in a wall dual is geodesically convex.
In particular it contains the missing vertex of a commuting square,
and any two hull points in the same component can be joined inside it. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem contains_self {Y:Set (V seeds)} {y:V seeds} (hy:y∈Y) : contains Y y := fun _ h=>⟨y,hy,h⟩

theorem convex {Y:Set (V seeds)} {x y z:V seeds} (hx:contains Y x) (hz:contains Y z)
    (bt:Between x y z) : contains Y y := by
  intro U side
  by_cases left:U∈x.chosen
  · exact hx U left
  by_cases right:U∈z.chosen
  · exact hz U right
  have wall:=y.contained side
  exact False.elim ((y.opposite U wall).mp (common_of_between bt ⟨(x.opposite U wall).mpr left,(z.opposite U wall).mpr right⟩) side)

theorem translate_hull (H:Subgroup G) (o:V seeds) {v:V seeds} (hv:contains (orbit H o) v) (h:H) :
    contains (orbit H o) (translateChoice h.val v) := by
  intro U choice
  obtain ⟨y,⟨k,rfl⟩,old⟩:=hv (shifted h.val⁻¹ U) choice
  refine ⟨translateChoice h.val (translateChoice k.val o),⟨h*k,(translateChoice_mul ..).symm⟩,old⟩

private theorem between_edge {a u b:V seeds} (edge:(dualGraph seeds).Adj a b) (bt:Between a u b) : a=u∨u=b := by
  have eq:=bt.2.2
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge] at eq
  by_cases zero:(dualGraph seeds).dist a u=0
  · exact .inl (bt.1.dist_eq_zero_iff.mp zero)
  · exact .inr (bt.2.1.dist_eq_zero_iff.mp (by omega))

theorem opposite_between {x y z t:V seeds} (xy:(dualGraph seeds).Adj x y) (xz:(dualGraph seeds).Adj x z)
    (yt:(dualGraph seeds).Adj y t) (zt:(dualGraph seeds).Adj z t) (neq:y≠z) : Between y t z := by
  have path:=yt.reachable.trans zt.symm.reachable
  have far:=path.one_lt_dist_of_ne_of_not_adj neq (by
    intro yz
    obtain ⟨v,⟨a,b,c⟩,_⟩:=median x y z xy.reachable yz.reachable
    rcases between_edge xy a with eq|eq <;> subst v
    · exact ((between_edge yz b).elim xy.ne.symm xz.ne)
    · exact ((between_edge xz.symm c).elim neq.symm xy.ne.symm))
  have small:=yt.reachable.dist_triangle_left z
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr yt,SimpleGraph.dist_eq_one_iff_adj.mpr zt.symm] at small
  refine ⟨yt.reachable,zt.symm.reachable,?_⟩
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr yt,SimpleGraph.dist_eq_one_iff_adj.mpr zt.symm]
  omega

/-- One edge towards the chosen basepoint, on an actual shortest path. -/
theorem descent {o x:V seeds} (reach:(dualGraph seeds).Reachable o x) (neq:o≠x) :
    ∃y, (dualGraph seeds).Adj y x ∧ Between o y x ∧ (dualGraph seeds).dist o y<(dualGraph seeds).dist o x := by
  let X:=dualGraph seeds
  obtain ⟨p,len⟩:=reach.symm.exists_walk_length_eq_dist
  have ends:p.length=X.dist o x:=len.trans SimpleGraph.dist_comm
  have nz:0<p.length:=by rw [ends]; exact Nat.pos_of_ne_zero (fun z=>neq (reach.dist_eq_zero_iff.mp z))
  have adj:X.Adj x (p.getVert 1):=by simpa using p.adj_getVert_succ (i:=0) nz
  have short:=SimpleGraph.dist_le (p.drop 1)
  rw [p.drop_length,SimpleGraph.dist_comm] at short
  have tri:=adj.symm.reachable.dist_triangle_right o
  have single:=SimpleGraph.dist_eq_one_iff_adj.mpr adj.symm
  change X.dist o x≤X.dist o (p.getVert 1)+X.dist (p.getVert 1) x at tri
  change X.dist o (p.getVert 1)≤p.length-1 at short
  refine ⟨p.getVert 1,adj.symm,⟨reach.trans adj.reachable,adj.symm.reachable,?_⟩,?_⟩ <;>
    dsimp only [X] at * <;> omega

#print axioms convex
#print axioms opposite_between
#print axioms descent
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

