import WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)
variable (W:Orbit a→Type) (s:∀q,Rooted (W q)) (b:∀q,Action (Fix a (d.point q)) (W q) (s q))

/-- The orbit index is kept explicitly so left translation acts inside
one and the same representative fibre. -/
structure Point where
  base:V
  orbit:Orbit a
  localPoint:W orbit
  index:orbitOf a base=orbit

theorem point_ext {x y:Point W} (first:x.base=y.base) (orbit:x.orbit=y.orbit) (last:HEq x.localPoint y.localPoint):x=y:=by
  rcases x with ⟨v,q,w,i⟩;rcases y with ⟨v',q',w',j⟩
  cases first;cases orbit;cases eq_of_heq last;rfl

noncomputable def localElement (g:G) (x:Point W):Fix a (d.point x.orbit):=
  ⟨defect d g x.base,by rw [←x.index];exact defect_fixes d g x.base⟩

noncomputable def move (g:G) (x:Point W):Point W:=
  ⟨a.act g x.base,x.orbit,(b x.orbit).act (localElement d W g x) x.localPoint,(orbit_act a g x.base).trans x.index⟩

theorem move_one (x:Point W):move d W s b 1 x=x:=by
  refine point_ext W (x:=move d W s b 1 x) (y:=x) (a.unit _) rfl ?_
  have eq:localElement d W 1 x=1:=by apply Subtype.ext;simp [localElement,defect,act_one]
  exact heq_of_eq (by change (b x.orbit).act (localElement d W 1 x) x.localPoint=x.localPoint;rw [eq];exact (b x.orbit).unit _)

theorem move_mul (g h:G) (x:Point W):move d W s b (g*h) x=move d W s b g (move d W s b h x):=by
  refine point_ext W (x:=move d W s b (g*h) x) (y:=move d W s b g (move d W s b h x)) (a.mul ..) rfl ?_
  have eq:localElement d W (g*h) x=(show Fix a (d.point x.orbit) from localElement d W g (move d W s b h x))*localElement d W h x:=by
    apply Subtype.ext
    change _=defect d g (a.act h x.base)*defect d h x.base
    simp [localElement,defect,act_mul,mul_assoc]
  exact heq_of_eq (by
    change (b x.orbit).act (localElement d W (g*h) x) x.localPoint=_
    rw [eq];exact (b x.orbit).mul _ _ _)

abbrev Fiber (v:V):={x:Point W // x.base=v}
noncomputable def chart (v:V):Fiber W v≃W (orbitOf a v) where
  toFun x:=cast (congrArg W ((congrArg (orbitOf a) x.property).symm.trans x.val.index).symm) x.val.localPoint
  invFun w:=⟨⟨v,orbitOf a v,w,rfl⟩,rfl⟩
  left_inv:=by
    rintro ⟨⟨u,q,w,idx⟩,eq⟩
    change u=v at eq
    subst v
    change orbitOf a u=q at idx
    subst q
    rfl
  right_inv _:=rfl

noncomputable def toBundle:(Point W)≃(Σv,Fiber W v) where
  toFun x:=⟨x.base,x,rfl⟩
  invFun x:=x.2.val
  left_inv _:=rfl
  right_inv:=by rintro ⟨v,x,h⟩;subst v;rfl

/-- Actual left action, induced from independent actions of the vertex
stabilizers on their chosen trees; the collapse to the base is equivariant. -/
noncomputable def bundleAction:MulAction G (Σv,Fiber W v) where
  smul g x:=toBundle W (move d W s b g ((toBundle W).symm x))
  one_smul x:=by
    change toBundle W (move d W s b 1 ((toBundle W).symm x))=x
    rw [move_one,Equiv.apply_symm_apply]
  mul_smul g h x:=by
    change toBundle W (move d W s b (g*h) ((toBundle W).symm x))=toBundle W (move d W s b g ((toBundle W).symm ((toBundle W) (move d W s b h ((toBundle W).symm x)))))
    rw [move_mul,Equiv.symm_apply_apply]

theorem collapse_equivariant (g:G) (x:Σv,Fiber W v):(@SMul.smul G _ (bundleAction d W s b).toSMul g x).1=a.act g x.1:=by
  exact congrArg (a.act g) x.2.property

#print axioms move_mul
#print axioms collapse_equivariant
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
