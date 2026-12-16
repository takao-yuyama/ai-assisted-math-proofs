import WellNestedWordProblem.CubicalGeometry.FilledGraphHyperbolicity
import WellNestedWordProblem.CubicalGeometry.FillingMarkedAuxiliaries

/-! The output of the first filling is an abstract marked
quotient. Transport its word metric to the concrete kernel
quotient acting on the actual filled graph. -/
namespace WellNestedWordProblem.Geometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A Q T : Type} [GroupLaw A] [GroupLaw Q] {ev : T→A}

def markingAlongEquiv (m : Marking ev) (e : A≃*Q) : Marking (e ∘ ev) :=
  m.project (⟨e,e.map_one,e.map_mul⟩ : MullerSchupp.CenterGeometry.Hom A Q) e.surjective

theorem norm_marking_along_equiv (m : Marking ev) (e : A≃*Q) (a : A) :
    (markingAlongEquiv m e).norm.len (e a)=m.norm.len a := by
  let f : MullerSchupp.CenterGeometry.Hom A Q := ⟨e,e.map_one,e.map_mul⟩
  obtain ⟨u,readU,lenU⟩ := m.shortest a
  obtain ⟨v,readV,lenV⟩ := (markingAlongEquiv m e).shortest (e a)
  have writeU : MullerSchupp.GrammarDifferences.read (e ∘ ev) u=e a := by
    have correct := (f.read ev u).symm
    change MullerSchupp.GrammarDifferences.read (e ∘ ev) u=e (MullerSchupp.GrammarDifferences.read ev u) at correct
    rwa [readU] at correct
  have writeV : MullerSchupp.GrammarDifferences.read ev v=a := by
    apply e.injective
    exact (f.read ev v).trans readV
  exact Nat.le_antisymm (by
    rw [←writeU,←lenU]
    exact (markingAlongEquiv m e).read_le u) (by
    rw [←lenV,←writeV]
    exact m.read_le v)

theorem word_distance_marking_along_equiv (m : Marking ev) (e : A≃*Q) (a b : A) :
    (wordDistance (markingAlongEquiv m e)).d (e a) (e b)=(wordDistance m).d a b := by
  change (markingAlongEquiv m e).norm.len ((e a)⁻¹*e b)=m.norm.len (a⁻¹*b)
  rw [←map_inv,←map_mul,norm_marking_along_equiv]

theorem four_point_marking_along_equiv (m : Marking ev) (e : A≃*Q) (C : ℕ)
    (hyperbolic : Rips.FourPoint (wordDistance m) C) :
    Rips.FourPoint (wordDistance (markingAlongEquiv m e)) C := by
  intro a b c o
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  obtain ⟨c,rfl⟩ := e.surjective c
  obtain ⟨o,rfl⟩ := e.surjective o
  simpa only [word_distance_marking_along_equiv] using hyperbolic a b c o

theorem marked_unit_ball_finite (m : Marking ev) : {a : A | (wordDistance m).d 1 a≤1}.Finite := by
  classical
  let F := (MullerSchupp.Treewidth.finiteBall m 1 1).toFinset
  exact F.finite_toSet.subset (fun a near=>List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 a 1 near))

end
end WellNestedWordProblem.Geometry

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G A : Type} [GroupLaw G] [GroupLaw A] {seeds : List (Set G)}

theorem finite_filled_cell_images_in_kernel_quotient
    (π : G→*A) (sur : Function.Surjective π)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map π)) :
    ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' π.ker)) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective π sur
  have comp : e.toMonoidHom.comp (QuotientGroup.mk' π.ker)=π := by ext; rfl
  intro c good
  let S := (stabilizer c).map (QuotientGroup.mk' π.ker)
  let f := S.equivMapOfInjective e.toMonoidHom e.injective
  have image : S.map e.toMonoidHom=(stabilizer c).map π := by
    rw [show S=(stabilizer c).map (QuotientGroup.mk' π.ker) from rfl,Subgroup.map_map,comp]
  let _ : Finite (S.map e.toMonoidHom) := image.symm ▸ images c good
  exact Finite.of_injective f f.injective

theorem filled_kernel_quotient_hyperbolic_marking (π : G→*A) (sur : Function.Surjective π)
    (hyp : ∃ (T : Type) (ev : T→A) (m : Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw (G⧸π.ker)
    ∃ (T : Type) (ev : T→G⧸π.ker) (m : Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C := by
  let _ : GroupLaw (G⧸π.ker) := WNPlane.projectLaw _
  obtain ⟨T,ev,m,C,four⟩ := hyp
  let e := (QuotientGroup.quotientKerEquivOfSurjective π sur).symm
  exact ⟨T,e ∘ ev,markingAlongEquiv m e,C,four_point_marking_along_equiv m e C four⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_kernel_quotient_hyperbolic_marking
