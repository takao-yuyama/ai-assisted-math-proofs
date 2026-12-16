import WNSurfaceGraphSchreierTree
import Mathlib.GroupTheory.RegularWreathProduct
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Spanning RegularWreathProduct
variable {X Q L M:Type} [Group Q] [Group L] [Group M] (π:FreeGroup X→*Q)

def travel (f:Edge Q X→L) : FreeGroup X→*L ≀ᵣ Q :=
  FreeGroup.lift (fun x=>⟨fun q=>f (q,x),π (FreeGroup.of x)⟩)

theorem travel_right (f:Edge Q X→L) (g:FreeGroup X) : (travel π f g).right=π g := by
  have h : rightHom.comp (travel π f)=π := FreeGroup.ext_hom _ _ (fun x=>by simp [travel])
  exact DFunLike.congr_fun h g

theorem travel_step (f:Edge Q X→L) (g:FreeGroup X) (e:Edge Q X) :
    (travel π f (g*generator e)).left 1=(travel π f g).left 1 * f ((π g)⁻¹,e.2) := by
  simp [travel,generator,←travel_right π f g]
  
def readLoop (f:Edge Q X→L) : π.ker→*L where
  toFun k := (travel π f k.val).left 1
  map_one' := by simp
  map_mul' a b := by
    change (travel π f (a.val*b.val)).left 1=_
    have ha : π a.val=1 := a.property
    simp [travel_right,ha]

theorem quiet_path (t:Tree π) (root:t.tree.root=1) (f:Edge Q X→L)
    (flat:∀e,inTree t e→f e=1) (q:Q) : (travel π f (path π t q)).left 1=1 := by
  by_cases h:q=t.tree.root
  · subst q; rw [path_root,map_one]; rfl
  · have ih := quiet_path t root f flat (t.tree.parent q)
    let e := t.bond q h
    have eq := congrArg (fun g:FreeGroup X=>(travel π f g).left 1) (gauge_bond t generator e ⟨q,h,rfl⟩)
    change (travel π f (path π t (src e)*generator e)).left 1=(travel π f (path π t (dst π e))).left 1 at eq
    rw [travel_step,path_image π t root,inv_inv,show (src e,e.2)=e from rfl,flat e ⟨q,h,rfl⟩,mul_one] at eq
    rcases t.joins q h with d|d
    · change src e=t.tree.parent q ∧ dst π e=q at d
      rwa [d.1,d.2,ih,eq_comm] at eq
    · change src e=q ∧ dst π e=t.tree.parent q at d
      rwa [d.1,d.2,ih] at eq
termination_by t.tree.height q
decreasing_by have l := t.tree.lower q h; omega

def taut (r:Q→FreeGroup X) : FreeGroup X→*(FreeGroup X) ≀ᵣ Q where
  toFun g := ⟨fun q=>r q*g*(r ((π g)⁻¹*q))⁻¹,π g⟩
  map_one' := by ext q <;> simp
  map_mul' g h := by ext q <;> simp [mul_assoc]

def mapValues (k:L→*M) : L ≀ᵣ Q→*M ≀ᵣ Q where
  toFun p := ⟨k∘p.left,p.right⟩
  map_one' := by ext q <;> simp
  map_mul' p r := by ext q <;> simp

theorem changeLabels (f:Edge Q X→L) (k:L→*M) (g:FreeGroup X) (q:Q) :
    (travel π (k∘f) g).left q=k ((travel π f g).left q) := by
  have h : travel π (k∘f)=(mapValues k).comp (travel π f) := FreeGroup.ext_hom _ _ (fun x=>by simp [travel,mapValues,Function.comp_def])
  exact congrArg (fun a:FreeGroup X→*M ≀ᵣ Q=>(a g).left q) h

end WellNestedWordProblem.SurfaceGraph.Schreier
