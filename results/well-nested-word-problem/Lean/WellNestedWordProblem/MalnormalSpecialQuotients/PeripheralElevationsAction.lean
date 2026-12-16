import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedParity
import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationConvex
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierOrbitBounds
import WellNestedWordProblem.CubicalGeometry.PeripheralTransport

/-! The geometric translate indexed by a peripheral coset
does not depend on the chosen representative, is superconvex,
and remains cobounded under its stabilizer in a finite cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G I:Type} [GroupLaw G] [Fintype I] {seeds:List (Set G)} (P:I→Subgroup G) (o:V seeds)
variable (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
@[instance_reducible] def regionAction:MulAction G (Region o) where
  smul:=regionMove o conn
  one_smul v:=Subtype.ext (translateChoice_one _)
  mul_smul g h v:=Subtype.ext (translateChoice_mul g h _).symm


theorem lift_elevation (R:I→Nat) (i:I) (r:G) (c:Coset P) (tag:representative P i r=c) (u:Region o)
    (inside:u∈hullRegion (P i) o (R i)):regionMove o conn r u∈elevation P o R c:=by
  subst c
  let q:G⧸P i:=QuotientGroup.mk r
  let h:=q.out⁻¹*r
  have hP:h∈P i:=QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  let v:=regionMove o conn h u
  refine ⟨v,carry (P i) (chunk (P i) o (R i)) (chunk_invariant (P i) o (R i)) ⟨h,hP⟩ inside,?_⟩
  change translateChoice q.out (translateChoice h u.val)=translateChoice r u.val
  rw [translateChoice_mul,show q.out*h=r by dsimp [h];group]

theorem move_elevation (R:I→Nat) (g:G) (c:Coset P) {x:Region o} (hx:x∈elevation P o R c):
    regionMove o conn g x∈elevation P o R (g•c):=by
  obtain ⟨u,hu,ux⟩:=hx
  have tag:representative P c.label (g*c.coset.out)=g•c:=by
    exact (show representative P c.label (g*c.coset.out)=g•representative P c.label c.coset.out from rfl).trans (congrArg (g•·) (own_rep P c))
  have same:regionMove o conn (g*c.coset.out) u=regionMove o conn g x:=Subtype.ext (by change translateChoice _ _=translateChoice _ _;rw [←translateChoice_mul,ux])
  exact same ▸ lift_elevation P o conn R c.label _ _ tag u hu

theorem orbit_elevation (R D:I→Nat) (qc:∀i,IntervalClose (orbit (P i) o) (D i)) (proper:∀r,(ball o r).Finite)
    (c:Coset P):
    letI := regionAction o conn
    ∃B:Nat,elevation P o R c⊆orbitNear (D:=regionDistance o) (WallChambers.root o) (MulAction.stabilizer G c) B:=by
  letI := regionAction o conn
  let O:=regionDistance o
  let z:=WallChambers.root o
  obtain ⟨B,near⟩:=elevation_near P o R D qc conn proper
  let r:=c.coset.out
  refine ⟨B+O.d z (regionMove o conn r⁻¹ z),?_⟩
  intro x hx
  obtain ⟨u,tag,small⟩:=near c x hx
  let h:=u*r⁻¹
  have rep:representative P c.label u=representative P c.label r:=tag.trans (own_rep P c).symm
  have in_:r⁻¹*u∈P c.label:=QuotientGroup.eq.mp ((coset_mk_inj P c.label rep).symm)
  have fixed:h∈MulAction.stabilizer G c:=(fixes_coset P c h).mpr (by simpa only [h,r, mul_assoc,inv_mul_cancel,mul_one] using in_)
  have d:=move_distance o conn u z (regionMove o conn r⁻¹ z)
  have shift:regionMove o conn u (regionMove o conn r⁻¹ z)=regionMove o conn h z:=Subtype.ext (translateChoice_mul ..)
  rw [shift] at d
  exact ⟨⟨h,fixed⟩,(O.triangle x (regionMove o conn u z) (regionMove o conn h z)).trans (Nat.add_le_add small d.le)⟩

include conn in
theorem translated_superconvex (R:I→Nat) (given:∀i,ContainsLines (regionDistance o) (hullRegion (P i) o (R i)))
    (c:Coset P):ContainsLines (regionDistance o) (elevation P o R c):=by
  rintro line ⟨B,near⟩ k
  let g:=c.coset.out
  let back:Line (regionDistance o):={
    atIndex j:=regionMove o conn g⁻¹ (line.atIndex j)
    isometric i j le:=(move_distance o conn g⁻¹ _ _).trans (line.isometric i j le) }
  have close (j:ℤ):back.atIndex j∈Superconvex.neighborhood (regionDistance o) (hullRegion (P c.label) o (R c.label)) B:=by
    obtain ⟨u,⟨v,hv,eq⟩,d⟩:=near j
    have unmove:regionMove o conn g⁻¹ u=v:=Subtype.ext (by change translateChoice g⁻¹ u.val=v.val;rw [←eq,translateChoice_mul,inv_mul_cancel,translateChoice_one])
    exact ⟨v,hv,by rw [←unmove];exact (move_distance o conn g⁻¹ _ _).le.trans d⟩
  refine ⟨back.atIndex k,given c.label back ⟨B,close⟩ k,?_⟩
  change translateChoice g (translateChoice g⁻¹ _)=_
  rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]

#print axioms move_elevation
#print axioms translated_superconvex
#print axioms orbit_elevation
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull
