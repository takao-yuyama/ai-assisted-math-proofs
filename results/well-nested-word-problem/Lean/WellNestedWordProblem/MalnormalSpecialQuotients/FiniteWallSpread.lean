import WellNestedWordProblem.MalnormalSpecialQuotients.WallBorderOrbits

/-! Lifted wall colours in an actual finite normal refinement
have the prescribed mutual separation in the cubical metric. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G T I:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)} [Fintype I]
variable (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))

def color (K:FiniteIndexNormalSubgroup G) (g:G) (U:Set G):Set (Set G):={u|∃k:G,k∈K ∧ shifted (k*g) U=u}

include conn in
theorem near_translate (U:Set G) (B:Nat) (near:∀p∈border o U,∃h:orientedStab U,(dualGraph seeds).dist p.val (translateChoice h.val o)≤B)
    (g:G) (x:Region o) (member:x∈border o (shifted g U)):
    ∃h:orientedStab U,(dualGraph seeds).dist x.val (translateChoice (g*h.val) o)≤B:=by
  let p:=regionMove o conn g⁻¹ x
  have shifted:=moved_border o conn (shifted g U) g⁻¹ member
  rw [shift_inv_shift] at shifted
  obtain ⟨h,dist⟩:=near p shifted
  have norm:=translated_distance g (p.property.symm.trans (conn h.val))
  change (dualGraph seeds).dist (translateChoice g (translateChoice g⁻¹ x.val)) (translateChoice g (translateChoice h.val o))=_ at norm
  rw [translateChoice_mul,mul_inv_cancel,translateChoice_one,translateChoice_mul] at norm
  exact ⟨h,norm.le.trans dist⟩

include conn in
theorem spread_refinement (m:Marking ev) (U:I→Set G) (closed:∀i,Separates (orientedStab (U i)))
    (F:Finset (V seeds)) (cover:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite)
    (S:Nat) (given:FiniteIndexNormalSubgroup G):∃K:FiniteIndexNormalSubgroup G,K.toSubgroup≤given.toSubgroup ∧
      ∀i g,uSpread o (color K g (U i)) S:=by
  classical
  let X:=dualGraph seeds
  choose B near using fun i=>border_orbit o conn F cover proper (U i)
  let A:=Finset.univ.sup B
  obtain ⟨R,safe⟩:=orbit_proper m o conn proper fixed (A+S+A)
  obtain ⟨K,sub,sep⟩:=separated_elevations m (fun i=>orientedStab (U i)) closed R given
  refine ⟨K,sub,?_⟩
  rintro i g _ ⟨k,hk,rfl⟩ _ ⟨l,hl,rfl⟩ ne x hx y hy
  by_contra! short
  obtain ⟨a,da⟩:=near_translate o conn (U i) (B i) (near i) (k*g) x hx
  obtain ⟨b,db⟩:=near_translate o conn (U i) (B i) (near i) (l*g) y hy
  let z:=l*k⁻¹
  let r:=k*g
  have kin:z∈K:=K.toSubgroup.mul_mem hl (K.toSubgroup.inv_mem hk)
  have lg:z*r=l*g:=by dsimp [z,r];group
  have bound:B i≤A:=Finset.le_sup (f:=B) (Finset.mem_univ i)
  have close:(wordDistance m).d (r*a.val) (z*r*b.val)≤R:=by
    apply safe
    rw [lg]
    let ax:=translateChoice (r*a.val) o
    let by_:=translateChoice (l*g*b.val) o
    have one: X.dist ax by_≤X.dist ax x.val+X.dist x.val by_:=(conn (r*a.val)).symm.trans x.property |>.dist_triangle_left _
    have two:= (x.property.symm.trans y.property).dist_triangle_left by_
    change X.dist x.val y.val≤S at short
    change X.dist x.val ax≤B i at da
    change X.dist y.val by_≤B i at db
    rw [X.dist_comm (u:=ax) (v:=x.val)] at one
    change X.dist x.val by_≤X.dist x.val y.val+X.dist y.val by_ at two
    change X.dist ax by_≤A+S+A;omega
  have member:=sep i r z kin a b close
  change shifted (r⁻¹*z*r) (U i)=U i at member
  apply ne
  have t:=congrArg (shifted r) member
  rw [shift_shift,show r*(r⁻¹*z*r)=z*r by group,lg] at t
  exact t.symm

#print axioms spread_refinement
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
