import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedIncidences
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedOrigins

/-! An actual red lift has a unique peripheral coset label. The
label can be recovered from its red cube and its Artin coordinate. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- The peripheral coset of a red lift is unique, and exists when
the local red initial vertex is connected to its designated foot. -/
theorem red_elevation_unique
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (i : I) (R : RedCube (Z i)) (u : AugmentedSite Z (o,0))
    (shape : u.face = originalRed Z i R)
    (reachable : ∃ g,Path (Z i).Y (p i) g (R.point ∅)) :
    ∃! c : Coset P, ∃ S : RedCube (Z c.label),
      u.face = originalRed Z c.label S ∧ Cube.AtPeripheralOrigin e P Z p c S (siteCoordinate Z (o,0) u) := by
  obtain ⟨g,red⟩ := reachable
  have shadow : (blackProjection Z (o,0) u).face = R.base := congrArg (project Z) shape
  have projected : ((blackProjection Z (o,0) u).face.corner ∅).1 = (Z i).vertex (R.point ∅) :=
    (congrArg (fun C : Cube X => (C.corner ∅).1) shadow).trans (R.projects ∅).symm
  have ambient : Path X o (siteCoordinate Z (o,0) u) ((Z i).vertex (R.point ∅)) :=
    projected ▸ DoubleDot.forget X (Cube.coordinate_path (blackProjection Z (o,0) u))
  obtain ⟨q,tag,unique⟩ := Cube.red_origin_coset e P Z p loops_at i R ambient red
  refine ⟨⟨i,q⟩,⟨R,shape,tag⟩,?_⟩
  rintro ⟨j,r⟩ ⟨S,shape',tag'⟩
  have eq : (Sigma.mk j S : Σ i,RedCube (Z i)) = ⟨i,R⟩ :=
    Sum.inr.inj (congrArg Subtype.val (shape'.symm.trans shape))
  have e_i : j = i := congrArg Sigma.fst eq
  subst j
  have e_R : S = R := by injection eq
  subst S
  exact congrArg (Coset.mk i) (unique r tag')

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_elevation_unique
