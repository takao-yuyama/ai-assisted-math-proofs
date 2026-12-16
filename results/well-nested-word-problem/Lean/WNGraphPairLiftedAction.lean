import WNGraphPairAffineTree
import WNBassAlternatives
import WNGeometryRootedPaths
namespace WellNestedWordProblem.GraphPair.RelativeTree
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.ResidualFreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] [DecidableEq G]

def induced (s:G→*Affine G) : Action G (FreeGroup G) (tree G) where
  act g:=move (s g)
  unit v:=by change move (s 1) v=v; rw [map_one,move_one]
  mul g h v:=by change move (s (g*h)) v=_; rw [map_mul,move_mul]
  edge g {_ _} p:=(action (G:=G)).edge (s g) p

variable (s:G→*Affine G) (proj:∀g,(s g).right=g)
theorem no_inversions : NoInversion (induced s) := fun g _ _ adj h=>no_flip (s g) _ _ adj h
include proj in
theorem freely : EdgeFree (induced s) := by
  intro g e eq
  have u:move (s g) e.src=e.src:=congrArg Edge.src eq
  have v:move (s g) e.dst=e.dst:=congrArg Edge.dst eq
  exact (proj g).symm.trans (edge_fix (s g) e.edge u v)

include proj in
theorem unique_fixed {g:G} (non:g≠1) {u v:FreeGroup G} (hu:move (s g) u=u) (hv:move (s g) v=v) : u=v := by
  by_contra ne
  obtain ⟨w,edge,fixes⟩:=WellNestedWordProblem.Geometry.TreeSplitting.fixed_edge_of_two (induced s) g ne hu hv
  exact non ((proj g).symm.trans (edge_fix (s g) edge hu fixes))

include proj in
/-- A freely indecomposable group cannot have two nontrivial elliptic
elements with different unique fixed vertices in this action. -/
theorem prevents (ind:Indecomposable G) {x y:G} (nx:x≠1) (ny:y≠1) {u v:FreeGroup G} (apart:u≠v)
    (first:move (s x) u=u) (second:move (s y) v=v) : False := by
  have moves (q:FreeGroup G) : ¬∀g,(induced s).act g q=q := by
    intro all; exact apart ((unique_fixed s proj nx first (all x)).trans (unique_fixed s proj ny (all y) second))
  obtain ⟨e⟩:=cyclic (no_inversions s) (freely s proj) ind moves
  have comm:y*x=x*y:=e.symm.injective (by rw [map_mul,map_mul,mul_comm])
  have fix:move (s x) (move (s y) u)=move (s y) u := by
    calc move (s x) (move (s y) u)=move (s (x*y)) u := by rw [map_mul,move_mul]
         _=move (s (y*x)) u := by rw [comm]
         _=move (s y) u := by rw [map_mul,move_mul,first]
  exact apart (unique_fixed s proj ny (unique_fixed s proj nx fix first) second)

theorem conjugate_fixes (k y:Affine G) (u:FreeGroup G) (h:move y u=u) : move (k*y*k⁻¹) (move k u)=move k u := by
  rw [←move_mul]; simpa only [mul_assoc,inv_mul_cancel,mul_one,move_mul,h]

include proj in
theorem two_vertex_obstruction (ind:Indecomposable G) (k:Affine G) {x y:G} (nx:x≠1) (ny:y≠1)
    (sx:s x=k*copy x*k⁻¹) (sy:s y=k*(shift*copy y*shift⁻¹)*k⁻¹) : False := by
  have copied (h:G):move (copy h) (1:FreeGroup G)=1:=by simp [move,copy]
  have apart:move k 1≠move k (move shift 1) := by
    intro eq
    have back:=congrArg (move k⁻¹) eq
    simp only [←move_mul,inv_mul_cancel,inv_mul_cancel_left,move_one] at back
    change (1:FreeGroup G)=FreeGroup.of (1:G)*translate G 1 1 at back
    simp at back
  apply prevents s proj ind nx ny apart
  · rw [sx]; exact conjugate_fixes _ _ _ (copied x)
  · rw [sy]; exact conjugate_fixes _ _ _ (conjugate_fixes _ _ _ (copied y))

#print axioms two_vertex_obstruction
end WellNestedWordProblem.GraphPair.RelativeTree
