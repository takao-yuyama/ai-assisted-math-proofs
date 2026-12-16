import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantTreeWalls

/-! The action on a family of fibres can be read from an action
on its total space. This supplies equivariant tree-wall charts
without selecting group elements on individual tree vertices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V W P : Type} [GroupLaw G] [MulAction G V] [MulAction G W] [MulAction G P]
variable {X : SimpleGraph V}

def groupTreeIso (move : WNPlane.TreeAction.Preserves G X) (g : G) : X≃g X where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    change X.Adj (g • x) (g • y) ↔ X.Adj x y
    refine ⟨fun adjacent=>?_,move g⟩
    simpa only [inv_smul_smul] using move g⁻¹ adjacent

def equivariantFiberMap {S : Type} [MulAction G S] (p : S→V)
    (moves : ∀ (g : G) x,p (g • x)=g • p x) (g : G) (v : V) :
    {x : S // p x=v} ≃ {x : S // p x=g • v} where
  toFun x := ⟨g • x.val,by rw [moves,x.property]⟩
  invFun x := ⟨g⁻¹ • x.val,by rw [moves,x.property,inv_smul_smul]⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.val)
  right_inv x := Subtype.ext (smul_inv_smul g x.val)

theorem sigma_fiber_point_injective {S : Type} (p : S→V) :
    Function.Injective (fun x : Σ v,{x : S // p x=v}=>x.2.val) := by
  rintro ⟨u,x,hx⟩ ⟨v,y,hy⟩ (eq : x=y)
  subst y
  subst u
  subst v
  rfl

variable (wallProj : W→V) (siteProj : P→V)
variable (wallMove : ∀ (g : G) w,wallProj (g • w)=g • wallProj w)
variable (siteMove : ∀ (g : G) x,siteProj (g • x)=g • siteProj x)
variable (F : WallMatches X (fun v=>{w : W // wallProj w=v}))
variable (A : WallSideCharts (P:=fun v=>{x : P // siteProj x=v}) F)

def groupWallChartsFromActions (move : WNPlane.TreeAction.Preserves G X)
    (movesMatch : ∀ g {u v} (w : {w : W // wallProj w=u}) (z : {z : W // wallProj z=v}),
      F.related ⟨g • u,equivariantFiberMap wallProj wallMove g u w⟩
        ⟨g • v,equivariantFiberMap wallProj wallMove g v z⟩ ↔ F.related ⟨u,w⟩ ⟨v,z⟩)
    (ports : ∀ g {u v} (x : {x : P // siteProj x=u}) (y : {y : P // siteProj y=v}),
      A.boundary (g • u) (g • v) (equivariantFiberMap siteProj siteMove g u x)
        (equivariantFiberMap siteProj siteMove g v y) ↔ A.boundary u v x y)
    (signs : ∀ g v (w : {w : W // wallProj w=v}) (x : {x : P // siteProj x=v}),
      A.sign (g • v) (equivariantFiberMap wallProj wallMove g v w) (equivariantFiberMap siteProj siteMove g v x)
        =A.sign v w x) :
    GroupWallCharts (G:=G) F A where
  chart g := {
    treeMap := groupTreeIso move g
    wallMap := equivariantFiberMap wallProj wallMove g
    siteMap := equivariantFiberMap siteProj siteMove g
    correspondence := movesMatch g
    boundaries := ports g
    signs := signs g }
  wall_one w := sigma_fiber_point_injective wallProj (one_smul G w.2.val)
  wall_mul g h w := sigma_fiber_point_injective wallProj (mul_smul g h w.2.val)
  site_one x := sigma_fiber_point_injective siteProj (one_smul G x.2.val)
  site_mul g h x := sigma_fiber_point_injective siteProj (mul_smul g h x.2.val)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.groupWallChartsFromActions
