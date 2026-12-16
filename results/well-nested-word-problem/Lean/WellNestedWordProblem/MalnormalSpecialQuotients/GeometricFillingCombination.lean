import WellNestedWordProblem.MalnormalSpecialQuotients.UseFilledHierarchy
import WellNestedWordProblem.MalnormalSpecialQuotients.FillingModelEquiv
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedModelFillings

/-! Filling the separated double-dot model and passing back through the
two finite-index normal covers. The remaining combination theorem is
stated explicitly. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.CubicalGeometry.Depth FillingWords WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section

namespace Development

variable {G L V I T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {ev : T → G} (X : Local E V) (o : V) (e : G ≃* loops X o)

theorem peripheral_frames_of_marking (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (ir : ∀ a, ¬E a a) (P : I → Subgroup G)
    (qc : ∀ i, ∃ Q, IsQuasiconvex m (P i) Q) :
    ∃ J : ℕ, Rips.FourPoint (metric X o) J ∧
      ∃ (Z : I → Peripheral X) (p : PeripheralFrame X o Z),
        (∀ i, Finite (Z i).W) ∧ (∀ i, p.basedLoops i = (P i).map (inclusion X o e)) ∧
        ∀ i, Superconvex.ContainsLines (metric X o) (p.support i) := by
  obtain ⟨J,hyper,near⟩ := marked_orbits X o e m C hyp
  have each (i : I) :
      ∃ (Z : Peripheral X), Finite Z.W ∧ ∃ z : Z.W, Z.vertex z = o ∧
        loops Z.Y z = (P i).map (inclusion X o e) ∧
        ∃ R : ℕ, sites Z.Y z = carrier X o ((P i).map (inclusion X o e)) R ∧
          Superconvex.ContainsLines (metric X o) (inside X o ((P i).map (inclusion X o e)) R) := by
    obtain ⟨Q,convex⟩ := qc i
    obtain ⟨N,bound⟩ := near (P i) Q convex
    have sub : (P i).map (inclusion X o e) ≤ loops X o := by
      rintro _ ⟨g,_,rfl⟩
      exact (e g).property
    obtain ⟨line,Z,finite,z,base,img,dev,_⟩ :=
      superconvex_model_with_development X o ir _ sub J N hyper bound
    exact ⟨Z,finite,z,base,img,N+4*J,dev,line⟩
  choose Z finite z base img R dev line using each
  let p : PeripheralFrame X o Z := PeripheralFrame.atBase z base
  refine ⟨J,hyper,Z,p,finite,fun i => (PeripheralFrame.at_base_loops z base i).trans (img i),?_⟩
  intro i
  have read : p.support i = inside X o ((P i).map (inclusion X o e)) (R i) := by
    ext x
    change (∃ y : sites (Z i).Y (z i), (1 : Artin E)*y.val = x.val) ↔
      x.val ∈ carrier X o ((P i).map (inclusion X o e)) (R i)
    rw [←dev i]
    constructor
    · rintro ⟨y,eq⟩
      rw [one_mul] at eq
      exact eq ▸ y.property
    · intro h
      exact ⟨⟨x.val,h⟩,one_mul _⟩
  rw [read]
  exact line i

end Development

namespace DoubleDot.Stage

variable {G L V I T : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V} {ev : T → G}

set_option maxHeartbeats 2200000 in
theorem filling_models_of_separated_geometry (combine : AlmostMalnormalTreeCombination)
    (Z : I → Peripheral X) [∀ i, Finite (Z i).W] (e : G ≃* loops X o) (P : I → Subgroup G)
    (p : PeripheralFrame X o Z) (geo : SeparatedGeometry X o e P Z p)
    (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) :
    Cover.FillingModels P := by
  let B := Cube.paritySubgroup o e
  let family := Cube.parityPeripheral o e P
  let d := Cube.parityDeckEquiv o e sy ir
  let faithful := separated_overlap_faithful Z e P p geo sy ir
  obtain ⟨M,U,filled⟩ := reached_hierarchy_after_peripherally_finite_fillings Z o e P p geo sy ir m C hyp
  have preservation : Cover.FillingModels family := by
    refine ⟨U,?_⟩
    intro N normal finite small
    let K := Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations family N)
    let π := QuotientGroup.mk' K
    let _ : M.toSubgroup.FiniteIndex := M.isFiniteIndex'
    have index : (M.toSubgroup.map π).FiniteIndex :=
      Subgroup.FiniteIndex.map_of_surjective (H := M.toSubgroup) (QuotientGroup.mk'_surjective K)
    exact @virtual_model_of_finite_index _ _ (M.toSubgroup.map π) index
      (covered_filled_hierarchy_model Z o combine K M faithful (filled N normal finite small))
  apply Cover.finite_extension_models B P
  exact Cover.filling_models_transport d family _
    (Cube.parity_peripheral_equiv o e P sy ir) preservation

end DoubleDot.Stage

private theorem separated_model_fillings_with_group
    {G L V I T : Type} [law : GroupLaw G] [actual : Group G] [Fintype L] [Finite V] [Fintype I]
    {E : L → L → Prop} {X : Local E V} {o : V} {ev : T → G}
    (group_eq : @Electric.Combing.toGroup G law = actual) (combine : AlmostMalnormalTreeCombination)
    (Z : I → Peripheral X) [∀ i, Finite (Z i).W] (e : G ≃* loops X o) (P : I → Subgroup G)
    (p : PeripheralFrame X o Z) (geo : SeparatedGeometry X o e P Z p)
    (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) :
    Cover.FillingModels P := by
  let claim (engine : Group G) : Prop :=
    letI := engine
    ∀ (f : G ≃* loops X o) (D : I → Subgroup G), SeparatedGeometry X o f D Z p → Cover.FillingModels D
  have native : claim (@Electric.Combing.toGroup G law) :=
    fun f D geometry => DoubleDot.Stage.filling_models_of_separated_geometry combine Z f D p geometry sy ir m C hyp
  exact (congrArg claim group_eq).mp native e P geo

set_option maxHeartbeats 2600000 in
private theorem marked_models_with_group_law {G T I : Type} [GroupLaw G] [Fintype I] {ev : T → G}
    (combine : AlmostMalnormalTreeCombination) (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (model : FiniteSpecialModel G)
    (P : I → Subgroup G) (qc : ∀ i, ∃ Q, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (g : G), Infinite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom : Subgroup G) →
      i = j ∧ g ∈ P i) : Cover.FillingModels P := by
  obtain ⟨L,V,finiteL,finiteV,E,sy,ir,X,o,⟨e⟩⟩ := model
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨J,hyper,Z,p,finiteZ,groups,lines⟩ := peripheral_frames_of_marking X o e m C hyp ir P qc
  let _ (i : I) := finiteZ i
  obtain ⟨N₁,N₂,N₃,⟨geo⟩⟩ := select_separated_geometric_cover e P p m J hyper ir groups lines am
  let π := QuotientGroup.mk' N₁.toSubgroup
  let ρ := QuotientGroup.mk' N₂.toSubgroup
  let τ := QuotientGroup.mk' N₃.toSubgroup
  let B := tripleCoverSubgroup π ρ τ X o e
  let e' := tripleCoverEquiv π ρ τ X o e
  let P' := Cover.inducedPeripheral B P
  let Z' := inducedElevation π ρ τ e P p
  let p' := elevationFrame π ρ τ e P p
  let _ : B.FiniteIndex := triple_cover_finite_index π ρ τ X o e
  let _ : Fintype (Cover.Label B P) := Fintype.ofFinite _
  let _ (i : Cover.Label B P) : Finite (Z' i).W := induced_elevation_finite π ρ τ e P p i
  let _ : GroupLaw B := WNPlane.projectLaw B
  obtain ⟨U,gen,n,K,hyper',_⟩ := finite_index_marking m B C hyp
  apply Cover.finite_extension_models B P
  have eq : @Electric.Combing.toGroup B (@WNPlane.projectLaw B B.toGroup) = B.toGroup := Group.ext rfl
  exact separated_model_fillings_with_group eq combine Z' e' P' p' geo sy ir n K hyper'

theorem marked_model_fillings_of_almost_malnormal_combination
    (combine : AlmostMalnormalTreeCombination) : SpecialFillingForMarkedModels := by
  intro G T I group finite ev m C hyp model P qc am
  let law : GroupLaw G := @WNPlane.projectLaw G group
  let claim (engine : Group G) : Prop :=
    letI := engine
    ∀ (M : FiniteSpecialModel G) (H : I → Subgroup G),
      (∀ i, ∃ Q, SetConvex (wordDistance m) (H i : Set G) Q) →
      (∀ i j (g : G), Infinite (H i ⊓ (H j).map (MulAut.conj g).toMonoidHom : Subgroup G) →
        i = j ∧ g ∈ H i) → Cover.FillingModels H
  have native : claim (@Electric.Combing.toGroup G law) := by
    let _ := law
    exact marked_models_with_group_law combine m C hyp
  have equal_group : @Electric.Combing.toGroup G law = group := Group.ext rfl
  exact (congrArg claim equal_group).mp native model P qc am

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.peripheral_frames_of_marking
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.filling_models_of_separated_geometry
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.marked_model_fillings_of_almost_malnormal_combination
