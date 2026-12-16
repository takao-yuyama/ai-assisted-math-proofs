import WellNestedWordProblem.MalnormalSpecialQuotients.VisibleCoreIncidenceOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexCosetCoreStabilizers

/-! Work with darts issuing from one vertex, on which the
vertex stabilizer acts. The visible incidences of a coset
form finitely many orbits under its local stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (moves : WNPlane.TreeAction.Preserves G X)
variable (v : V)

abbrev IncidentDart (v : V) := {d : X.Dart // d.fst=v}

@[instance_reducible] def incidentDartAction : MulAction (MulAction.stabilizer G v) (IncidentDart (X:=X) v) where
  smul g d := ⟨translateTreeDart moves g.val d.val,
    (congrArg (g.val • ·) d.property).trans g.property⟩
  one_smul d := by
    apply Subtype.ext
    exact Dart.ext _ _ (Prod.ext (one_smul G d.val.fst) (one_smul G d.val.snd))
  mul_smul g h d := by
    apply Subtype.ext
    exact Dart.ext _ _ (Prod.ext (mul_smul g.val h.val d.val.fst) (mul_smul g.val h.val d.val.snd))

variable (H : Subgroup G) (U : Set V)

def coreCosetSeesDart (d : IncidentDart (X:=X) v) (z : G⧸H) : Prop :=
  coreCosetVisible H U d.val.fst z ∧ coreCosetVisible H U d.val.snd z

variable (stable : ∀ (h : H) x, h.val • x∈U ↔ x∈U)

include stable in
theorem core_coset_sees_dart_equivariantly (g : MulAction.stabilizer G v)
    (d : IncidentDart (X:=X) v) (z : G⧸H) :
    letI := incidentDartAction moves v
    coreCosetSeesDart v H U (g • d) (g.val • z) ↔ coreCosetSeesDart v H U d z :=
  and_congr (core_coset_visibility_equivariant H U stable g.val d.val.fst z)
    (core_coset_visibility_equivariant H U stable g.val d.val.snd z)

include stable in
theorem finite_visible_incident_orbit_bank {I : Type} [Finite I]
    (a : I → X.Dart)
    (bank : ∀ d : X.Dart, d.fst∈U → d.snd∈U →
      ∃ (i : I) (h : H),h.val • (a i).fst=d.fst ∧ h.val • (a i).snd=d.snd) (z : G⧸H) :
    letI := incidentDartAction moves v
    HasOrbitBank (MulAction.stabilizer (MulAction.stabilizer G v) z)
      {d : IncidentDart (X:=X) v | coreCosetSeesDart v H U d z} := by
  let _ := incidentDartAction moves v
  let _ := treeDartAction (G:=G) moves
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective z
  let K := MulAction.stabilizer (MulAction.stabilizer G v) (QuotientGroup.mk g : G⧸H)
  let π := (MulAction.stabilizer G v).subtype
  let M := K.map π
  let S := {d : X.Dart | d.fst=v ∧ g⁻¹ • d.fst∈U ∧ g⁻¹ • d.snd∈U}
  have b : HasOrbitBank M S := finite_incidence_bank_for_visible_core_coset moves H U stable a bank v g
  obtain ⟨J,fJ,edge,read⟩ := b
  have atBank (i : J) : edge i∈S := read ▸ ⟨i,1,one_smul _ _⟩
  let f (i : J) : IncidentDart (X:=X) v := ⟨edge i,(atBank i).1⟩
  refine ⟨J,fJ,f,?_⟩
  ext p
  constructor
  · rintro ⟨i,k,rfl⟩
    have h : (k.val • f i).val∈S := by
      rw [←read]
      exact ⟨i,⟨k.val.val,⟨k.val,k.property,rfl⟩⟩,rfl⟩
    exact ⟨(core_coset_visibility_at_mk H U stable g _).mpr h.2.1,
      (core_coset_visibility_at_mk H U stable g _).mpr h.2.2⟩
  · intro h
    have hp : p.val∈S := ⟨p.property,(core_coset_visibility_at_mk H U stable g _).mp h.1,
      (core_coset_visibility_at_mk H U stable g _).mp h.2⟩
    obtain ⟨i,k,readK⟩ := read.symm ▸ hp
    obtain ⟨l,hl,eq⟩ := k.property
    refine ⟨i,⟨l,hl⟩,Subtype.ext ?_⟩
    change l.val • (edge i)=p.val
    change k.val • (edge i)=p.val at readK
    change l.val=k.val at eq
    rwa [eq]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_visible_incident_orbit_bank
