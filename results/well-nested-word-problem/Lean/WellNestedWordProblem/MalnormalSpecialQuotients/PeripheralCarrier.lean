import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexCarrier
import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexCore
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChambers

/-! A cocompact invariant connected convex carrier descends to a
finite peripheral local map over the specified cubical model.
The image of its based group is exactly the prescribed subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G L U:Type} [GroupLaw G] {seeds:List (Set G)} {E:L→L→Prop}
variable (H:Subgroup G) (o:V seeds) (Y:Set (V seeds))
variable (conn:ConnectedOrbit H o) (stable:∀h:H,∀v∈Y,translateChoice h.val v∈Y)

include stable in
theorem carry (h:H) {v:V seeds} (hv:contains Y v):contains Y (translateChoice h.val v):=by
  intro U choice
  obtain ⟨y,hy,old⟩:=hv (shifted h.val⁻¹ U) choice
  exact ⟨translateChoice h.val y,stable h y hy,old⟩

@[instance_reducible] def interiorAction:MulAction H (Interior Y o) where
  smul h v:=⟨translateChoice h.val v.val,(conn h).trans (translate_reachable h.val v.property.1),carry H Y stable h v.property.2⟩
  one_smul _:=Subtype.ext (translateChoice_one _)
  mul_smul g h v:=Subtype.ext (translateChoice_mul g.val h.val v.val).symm

theorem finite_interior (F:Finset (V seeds)) (reps:∀v,(dualGraph seeds).Reachable o v→contains Y v→∃h:H,∃u∈F,translateChoice h.val u=v):
    letI:=interiorAction H o Y conn stable; Finite (Orbit H (Interior Y o)):=by
  classical
  letI:=interiorAction H o Y conn stable
  let D:=F.filter (fun v=>(dualGraph seeds).Reachable o v ∧ contains Y v)
  let value (u:D):Interior Y o:=⟨u.val,(Finset.mem_filter.mp u.property).2⟩
  apply Finite.of_surjective (fun a:D=>point H (value a))
  intro v
  obtain ⟨x,rfl⟩:=Quotient.mk_surjective v
  obtain ⟨h,u,inside,e⟩:=reps x.val x.property.1 x.property.2
  have back:(h⁻¹•x:Interior Y o).val=u:=by
    change translateChoice h.val⁻¹ x.val=u
    rw [←e,translateChoice_mul,inv_mul_cancel,translateChoice_one]
  let a:D:=⟨u,Finset.mem_filter.mpr ⟨inside,back ▸ (h⁻¹•x:Interior Y o).property⟩⟩
  exact ⟨a,(congrArg (point H) (show value a=h⁻¹•x from Subtype.ext back.symm)).trans (orbit_move h⁻¹ x)⟩

include conn stable in
theorem descend (T:Labeled seeds E) (X:Local E U) (at_:o∈Y)
    (F:Finset (V seeds)) (reps:∀v,(dualGraph seeds).Reachable o v→contains Y v→∃h:H,∃u∈F,translateChoice h.val u=v)
    (mv:∀a,∀h:H,∀{x y},T.lab.edge a x y→T.lab.edge a (translateChoice h.val x) (translateChoice h.val y))
    (π:V seeds→U) (same:∀h:H,∀v,π (translateChoice h.val v)=π v)
    (edgesOver:∀a,∀{x y},T.lab.edge a x y→X.edge a (π x) (π y))
    (f:H→*Artin E) (dev:V seeds→Artin E) (base:dev o=1)
    (step:∀a,∀{x y},T.lab.edge a x y→dev y=dev x*gen E a) (orbitValues:∀h:H,dev (translateChoice h.val o)=f h):
    ∃P:DoubleDot.Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=π o ∧ loops P.Y p=f.range ∧
      ∃q:Interior Y o→P.W,Function.Surjective q ∧ (∀u,P.vertex (q u)=π u.val) ∧
        ∀u v,q u=q v ↔ ∃h:H,translateChoice h.val v.val=u.val:=by
  letI:=interiorAction H o Y conn stable
  let S:=insideLocal Y o T
  let basepoint:=distinguished Y o at_
  have eqv (a:L):Equivariant H (S.edge a):=fun h {_ _} e=>mv a h e
  let π' : Orbit H (Interior Y o)→U:=Quotient.lift (fun v:Interior Y o=>π v.val) (by
    rintro a b ⟨h,e⟩
    exact (congrArg (fun k:Interior Y o=>π k.val) e).symm.trans (same h b.val))
  let P:DoubleDot.Peripheral X:={
    W:=Orbit H (Interior Y o)
    Y:=quotientLocal S eqv
    vertex:=π'
    map_edge:=by rintro a _ _ ⟨u,v,rfl,rfl,e⟩; exact edgesOver a e }
  refine ⟨P,finite_interior H o Y conn stable F reps,point H basepoint,rfl,?_,point H,Quotient.mk_surjective,fun _=>rfl,?_⟩
  · exact loops_eq_image S eqv basepoint f (fun u=>dev u.val) base (fun a {_ _} h=>step a h) orbitValues (fun h=>inside_connected Y o T at_ (h•basepoint))
  · intro u v
    constructor
    · intro eq
      obtain ⟨h,k⟩:=Quotient.exact eq
      exact ⟨h,congrArg Subtype.val k⟩
    · rintro ⟨h,k⟩
      exact Quotient.sound ⟨h,Subtype.ext k⟩

theorem chunk_invariant (R:Nat) (h:H) (v:V seeds) (hv:v∈chunk H o R):translateChoice h.val v∈chunk H o R:=by
  obtain ⟨_,⟨g,rfl⟩,near⟩:=hv
  exact ⟨translateChoice h.val (translateChoice g.val o),⟨h*g,(translateChoice_mul ..).symm⟩,
    translate_reachable h.val near.1,(translated_distance h.val near.1).le.trans near.2⟩

#print axioms descend
#print axioms chunk_invariant
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

