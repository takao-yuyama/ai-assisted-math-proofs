import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalHullConvex
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreLabels

/-! The connected halfspace hull of a subgroup orbit inherits an
action. Its orbit space of vertices is finite under the bounded
interval and finite ball hypotheses. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

abbrev ConnectedOrbit (H:Subgroup G) (o:V seeds) := ∀h:H,(dualGraph seeds).Reachable o (translateChoice h.val o)

def Site (H:Subgroup G) (o:V seeds) := {v:V seeds // (dualGraph seeds).Reachable o v ∧ contains (orbit H o) v}

def siteBase (H:Subgroup G) (o:V seeds) : Site H o :=
  ⟨o,.refl _,contains_self ⟨1,translateChoice_one o⟩⟩

def siteAction (H:Subgroup G) (o:V seeds) (conn:ConnectedOrbit H o) : MulAction H (Site H o) where
  smul h v:=⟨translateChoice h.val v.val,(conn h).trans (translate_reachable h.val v.property.1),translate_hull H o v.property.2 h⟩
  one_smul _:=Subtype.ext (translateChoice_one _)
  mul_smul g h v:=Subtype.ext (translateChoice_mul g.val h.val v.val).symm

theorem siteFinite (H:Subgroup G) (o:V seeds) (D:Nat) (qc:IntervalClose (orbit H o) D)
    (conn:ConnectedOrbit H o) (proper:∀R,(ball o R).Finite) :
    letI:=siteAction H o conn; Finite (Orbit H (Site H o)) := by
  classical
  letI:=siteAction H o conn
  obtain ⟨F,rep⟩:=finite_hull_orbits H o D qc conn proper
  let F':=F.filter (fun v=>(dualGraph seeds).Reachable o v ∧ contains (orbit H o) v)
  let lookup (u:F') : Site H o:=⟨u.val,(Finset.mem_filter.mp u.property).2⟩
  apply Finite.of_surjective (fun u:F'=>point H (lookup u))
  intro v
  obtain ⟨x,rfl⟩:=Quotient.mk_surjective v
  obtain ⟨h,y,mem,e⟩:=rep x.val x.property.1 x.property.2
  have back:(h⁻¹•x : Site H o).val=y:=by
    change translateChoice h.val⁻¹ x.val=y
    rw [←e,translateChoice_mul,inv_mul_cancel,translateChoice_one]
  let u:F':=⟨y,Finset.mem_filter.mpr ⟨mem,back ▸ (h⁻¹•x : Site H o).property⟩⟩
  have eq : lookup u=h⁻¹•x:=Subtype.ext back.symm
  exact ⟨u,(congrArg (point H) eq).trans (orbit_move h⁻¹ x)⟩

#print axioms siteFinite
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

