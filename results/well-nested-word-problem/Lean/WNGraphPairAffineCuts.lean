import WNGraphPairAffineTree
import WNGraphPairPeripheralEnds
import WNGeometryBoundaryEnds
namespace WellNestedWordProblem.GraphPair.RelativeTree
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] [DecidableEq G]
def distinguishes (g:G) := decide (g=1)
def half (v:FreeGroup G) := adjustedSide distinguishes false v

theorem skip (g:G) (v:FreeGroup G) (d:Direction G) (away:g*d.1≠1) :
    half (v*letter (g*d.1,d.2))=half v := by
  simpa only [half,distinguishes,decide_eq_false away] using factor_step (distinguishes (G:=G)) (g*d.1,d.2) v

theorem avoids (g:G) (w:List (Direction G)) (v:FreeGroup G) (out:∀d∈w,g*d.1≠1) :
    half (v*translate G g (FreeGroup.mk w))=half v := by
  induction w generalizing v with
  | nil=>change half (v*translate G g 1)=half v; rw [map_one,mul_one]
  | cons d w ih=>
    have expand:FreeGroup.mk (d::w)=letter d*FreeGroup.mk w:=by rw [←mk_letter,FreeGroup.mul_mk]; rfl
    rw [expand,map_mul,on_letter,←mul_assoc,ih _ (fun e he=>out e (List.mem_cons_of_mem _ he))]
    exact skip _ _ _ (out d (List.mem_cons_self ..))

def bad (s:G→*Affine G) (ev:T→G) (ls:List T) : List G :=
  ls.flatMap (fun t=>(s (ev t)).left.toWord.map (fun d=>d.1⁻¹))

theorem along_edge (s:G→*Affine G) (proj:∀g,(s g).right=g) {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (x y:G)
    (away:x∉bad s ev m.letters) (edge:MullerSchupp.Layers.Edge ev x y) : half (s y).left=half (s x).left := by
  obtain ⟨t,rfl⟩:=edge
  change half (s (x*ev t)).left=_
  rw [map_mul,SemidirectProduct.mul_left,proj]
  let w:=(s (ev t)).left.toWord
  have good (d:Direction G) (hd:d∈w) : x*d.1≠1 := by
    intro eq; apply away
    exact List.mem_flatMap.mpr ⟨t,m.all t,List.mem_map.mpr ⟨d,hd,(eq_inv_of_mul_eq_one_left eq).symm⟩⟩
  simpa only [w,FreeGroup.mk_toWord] using avoids x w (s x).left good

theorem along_walk (s:G→*Affine G) (proj:∀g,(s g).right=g) {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) {x y:G}
    (path:WalkIn (MullerSchupp.Layers.Edge ev) (fun v=>v∉bad s ev m.letters) x y) : half (s x).left=half (s y).left := by
  induction path with
  | nil=>rfl
  | snoc rest e _ ih=>exact ih.trans (along_edge s proj m _ _ rest.last e).symm

#print axioms along_edge
end WellNestedWordProblem.GraphPair.RelativeTree
