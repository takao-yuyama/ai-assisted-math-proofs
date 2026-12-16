import WNGraphPairCayleyActionTree
import Mathlib.GroupTheory.SemidirectProduct
namespace WellNestedWordProblem.GraphPair.RelativeTree
open MullerSchupp.GroupTree WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G]
def translate (G:Type) [Group G] : G→*MulAut (FreeGroup G) where
  toFun g:=FreeGroup.freeGroupCongr (Equiv.mulLeft g)
  map_one':=by
    apply MulEquiv.ext; intro x
    change FreeGroup.map (fun i:G=>1*i) x=x
    simp
  map_mul' g h:=by
    apply MulEquiv.ext; intro x
    change FreeGroup.map (fun i:G=>g*h*i) x=FreeGroup.map (fun i=>g*i) (FreeGroup.map (fun i=>h*i) x)
    rw [FreeGroup.map.comp]; simp [Function.comp_def,mul_assoc]

abbrev Affine (G:Type) [Group G] := FreeGroup G ⋊[translate G] G
abbrev copy : G→*Affine G := SemidirectProduct.inr
abbrev project : Affine G→*G := SemidirectProduct.rightHom
def shift : Affine G := SemidirectProduct.inl (FreeGroup.of (1:G))
def move (q:Affine G) (v:FreeGroup G) := q.left*translate G q.right v

theorem move_one (v:FreeGroup G) : move (1:Affine G) v=v := by simp [move]
theorem move_mul (g h:Affine G) (v:FreeGroup G) : move (g*h) v=move g (move h v) := by
  simp [move,mul_assoc]

theorem on_letter (g:G) (d:Direction G) : translate G g (letter d)=letter (g*d.1,d.2) := by
  rcases d with ⟨h,b⟩; cases b <;> simp [letter,translate]
theorem move_edge (q:Affine G) (v:FreeGroup G) (d:Direction G) :
    move q (v*letter d)=move q v*letter (q.right*d.1,d.2) := by simp only [move,map_mul,on_letter,mul_assoc]

def action [DecidableEq G] : Action (Affine G) (FreeGroup G) (tree G) where
  act:=move
  unit:=move_one
  mul:=move_mul
  edge q {x y} h:=by
    obtain ⟨d,rfl⟩:=(edge_iff x y).mp h
    exact (edge_iff ..).mpr ⟨_,move_edge q x d⟩

theorem transparent (q:Affine G) (r:Affine G) (eq:q=r) : q.right=r.right:=congrArg SemidirectProduct.right eq

theorem same_label {d e:Direction G} (eq:letter d=letter e) : d=e := by
  classical
  have h:=congrArg FreeGroup.toWord eq
  rw [←mk_letter,←mk_letter] at h
  simpa using h
theorem edge_fix [DecidableEq G] (q:Affine G) {x y:FreeGroup G} (adj:(tree G).Adj x y)
    (hx:move q x=x) (hy:move q y=y) : q.right=1 := by
  obtain ⟨d,rfl⟩:=(edge_iff _ _).mp adj
  rw [move_edge,hx] at hy
  have labels:=same_label (mul_left_cancel hy)
  exact mul_right_cancel (show q.right*d.1=1*d.1 by simpa using congrArg Prod.fst labels)

theorem no_flip [DecidableEq G] : NoInversion (action (G:=G)) := by
  intro q x y adjacent f b
  obtain ⟨d,rfl⟩:=(edge_iff _ _).mp adjacent
  change move q x=x*letter d at f
  change move q (x*letter d)=x at b
  rw [move_edge,f,mul_assoc] at b
  have cancel:letter d*letter (q.right*d.1,d.2)=1:=mul_left_cancel (b.trans (mul_one x).symm)
  have opposite:letter (opposite d)=letter (q.right*d.1,d.2) := by rw [opposite_letter]; exact (inv_eq_of_mul_eq_one_right cancel)
  have both:=congrArg Prod.snd (same_label opposite)
  cases h:d.2 <;> simp [WellNestedWordProblem.GraphPair.opposite,h] at both

#print axioms no_flip
end WellNestedWordProblem.GraphPair.RelativeTree
