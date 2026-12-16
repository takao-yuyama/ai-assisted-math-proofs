import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexWallCoordinates
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierPullbackCuts

/-! A cut from a finite-index subgroup extends to the ambient
group using its equivariant coordinates. The original sign
and the cocompact support are retained. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G A B : Type} [GroupLaw G] {ev : A→G}
variable (P : Subgroup G)

theorem finite_index_cut_support_for_coordinates [P.FiniteIndex] (m : Marking ev)
    {gen : B→P} (n : letI := WNPlane.projectLaw P; Marking gen)
    (coord : letI := WNPlane.projectLaw P
      letI := finiteIndexLeftAction P
      CarrierOrbitCoordinates (wordDistance n) (wordDistance m) (1 : G))
    (K : Subgroup P)
    (side : P→Bool) (R : ℕ)
    (apart : letI := WNPlane.projectLaw P
      ∀ x y,(wordDistance n).d x y≤1 →
        ¬WellNestedWordProblem.Geometry.Walls.NearSet (wordDistance n) R x (K : Set P) →
        ¬WellNestedWordProblem.Geometry.Walls.NearSet (wordDistance n) R y (K : Set P) → side x=side y)
    (stable : ∀ g∈K,∀ x,side (g*x)=side x) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    letI := finiteIndexLeftAction P
    let sign := pulledCarrierCut coord side
    ∃ support : Set G,HasOrbitBank (K.map P.subtype) support ∧
      (∀ g∈K.map P.subtype,∀ x,sign (g*x)=sign x) ∧
      ∀ x y,(wordDistance m).d x y≤1 → x∉support → y∉support → sign x=sign y := by
  classical
  let _ := WNPlane.projectLaw P
  let _ := finiteIndexLeftAction P
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let _ : Finite (Orbit P G) := finite_index_left_action_has_finite_orbits P
  let S := pulledCarrierSupport coord K R
  have proper (B : ℕ) : {x : P | (wordDistance n).d x 1≤B}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall n 1 B).toFinset.finite_toSet.subset
    intro x hx
    exact List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball n 1 x B
      (((wordDistance n).symm 1 x).le.trans hx))
  obtain ⟨I,finiteI,u,read⟩ := pulled_carrier_support_has_orbit_bank coord K R
    (MullerSchupp.CenterGeometry.dist_translate n.norm) proper
  refine ⟨S,⟨I,finiteI,u,?_⟩,?_,?_⟩
  · change orbitBank (K.map P.subtype) u=pulledCarrierSupport coord K R
    rw [←read]
    ext x
    constructor
    · rintro ⟨i,g,rfl⟩
      obtain ⟨h,inK,eq⟩ := g.property
      exact ⟨i,⟨h,inK⟩,congrArg (fun z : G=>z*u i) eq⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨i,⟨h.val.val,⟨h.val,h.property,rfl⟩⟩,rfl⟩
  · rintro _ ⟨g,hg,rfl⟩ x
    exact pulled_carrier_cut_invariant coord K side stable g hg x
  · exact fun x y step out _=>pulled_carrier_cut_constant_away_from_support coord
      (OrdinaryHyperbolicity.geodesic n) K R side apart step out

theorem finite_index_cut_extension [P.FiniteIndex] (m : Marking ev)
    {gen : B→P} (n : letI := WNPlane.projectLaw P; Marking gen) (K : Subgroup P)
    (side : P→Bool) (R : ℕ)
    (apart : letI := WNPlane.projectLaw P
      ∀ x y,(wordDistance n).d x y≤1 →
        ¬WellNestedWordProblem.Geometry.Walls.NearSet (wordDistance n) R x (K : Set P) →
        ¬WellNestedWordProblem.Geometry.Walls.NearSet (wordDistance n) R y (K : Set P) → side x=side y)
    (stable : ∀ g∈K,∀ x,side (g*x)=side x) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    ∃ (sign : G→Bool) (support : Set G),
      (∀ h : P,sign h.val=side h) ∧ HasOrbitBank (K.map P.subtype) support ∧
      (∀ g∈K.map P.subtype,∀ x,sign (g*x)=sign x) ∧
      ∀ x y,(wordDistance m).d x y≤1 → x∉support → y∉support → sign x=sign y := by
  let _ := WNPlane.projectLaw P
  let _ := finiteIndexLeftAction P
  obtain ⟨C⟩ := finite_index_word_coordinates P m n
  obtain ⟨S,bank,keeps,away⟩ := finite_index_cut_support_for_coordinates P m n C K side R apart stable
  refine ⟨pulledCarrierCut C side,S,?_,bank,keeps,away⟩
  intro h
  have eq : h • (1 : G)=h.val := mul_one _
  exact eq ▸ pulled_carrier_cut_at_base_orbit C side h

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_index_cut_extension
