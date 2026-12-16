import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedRedInduction
import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedCutActions
import WellNestedWordProblem.MalnormalSpecialQuotients.ParityPeripheralQuasiconvex
import WellNestedWordProblem.MalnormalSpecialQuotients.ParityPeripheralFamily
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexIntrinsic
import WellNestedWordProblem.MalnormalSpecialQuotients.HierarchySplittings

/-! The actual parity hierarchy uses a finite peripheral family
and one intrinsic hyperbolic word metric for every reached group. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WNPlane
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
abbrev ParityLabel := Cover.Label (Cube.paritySubgroup o e) P

include geo sy ir in
theorem reached_cut_peripheral_full (j : ReachedStage Z o) :
    TreeFilling.Full (Cube.parityPeripheral o e P) (reachedStageImage Z o j) := by
  let _ := Cube.redLabelAction o e P
  have f := all_stages_full Z e P p geo sy ir j.val.root (chosenRoute Z o j)
  intro i x large n
  exact f (Cube.parityCoset o e P i) x large n

include geo sy ir in
theorem reached_cut_peripheral_elliptic (j : ReachedCut Z o) :
    letI := WNPlane.projectLaw (Deck (X := X) (o := o))
    let faithful := separated_overlap_faithful Z e P p geo sy ir
    letI := reachedCutAction Z o j faithful
    TreeFilling.EllipticAt (Cube.parityPeripheral o e P) (reachedStageImage Z o j.stage) (ReachedCutVertex Z o j) := by
  let _ := WNPlane.projectLaw (Deck (X := X) (o := o))
  let _ := Cube.redLabelAction o e P
  let faithful := separated_overlap_faithful Z e P p geo sy ir
  let _ := reachedCutAction Z o j faithful
  let H := reachedStageImage Z o j.stage
  let r := j.stage.val.root
  let route := chosenRoute Z o j.stage
  let χ := cutImageEquiv Z o j faithful
  change TreeFilling.EllipticAt (Cube.parityPeripheral o e P) H (ReachedCutVertex Z o j)
  intro i x contained
  let b := Cube.parityCoset o e P i
  have conjugate : MulAction.stabilizer (Deck (X := X) (o := o)) (x • b) =
      (Cube.parityPeripheral o e P i).map (MulAut.conj x).toMonoidHom :=
    MulAction.stabilizer_smul_eq_stabilizer_map_conj x b
  have inside : MulAction.stabilizer (Deck (X := X) (o := o)) (x • b) ≤ H := by
    rw [conjugate]
    rintro _ ⟨g,hg,rfl⟩
    exact contained ⟨g,hg⟩
  obtain ⟨v,fix⟩ := all_peripheral_stabilizers_elliptic Z e P p geo sy ir r route j.wall (x • b) inside
  refine ⟨v,?_⟩
  intro n h eq
  apply fix (χ.symm h)
  have loc : stageDeckHom Z r route (χ.symm h) = h.val :=
    congrArg Subtype.val (χ.apply_symm_apply h)
  rw [loc,eq,conjugate]
  exact ⟨n.val,n.property,rfl⟩

variable {T : Type} {ev : T → G}

theorem uniform_qc {K A U : Type} [Fintype K] [GroupLaw A] {l : U → A}
    (n : Marking l) (H : K → Subgroup A) (bounds : ∀ j, ∃ Q : ℕ, IsQuasiconvex n (H j) Q) :
    ∃ Q : ℕ, ∀ j, IsQuasiconvex n (H j) Q := by
  classical
  choose q proof using bounds
  refine ⟨Finset.univ.sup q,fun j a ha hb i hi => ?_⟩
  obtain ⟨z,hz,close⟩ := proof j a ha hb i hi
  exact ⟨z,hz,close.trans (Finset.le_sup (Finset.mem_univ j))⟩

omit [Fintype I] [∀ i, Finite (Z i).W] in
include sy ir in
theorem parity_deck_intrinsic_geometry (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw (Deck (X := X) (o := o))
    ∃ (U : Type) (gen : U → Deck (X := X) (o := o)) (n : Marking gen) (K : ℕ),
      Rips.FourPoint (wordDistance n) K ∧
      ∀ H : Subgroup (Deck (X := X) (o := o)),
        (∃ Q, IsQuasiconvex m (H.map (originalDeckHom X o e)) Q) → ∃ R, IsQuasiconvex n H R := by
  let _ := WNPlane.projectLaw (Deck (X := X) (o := o))
  let f := originalDeckHom X o e
  have injective := e.symm.injective.comp (Cube.ambient_deck_injective o sy ir)
  let _ : (Cube.paritySubgroup o e).FiniteIndex := Cube.parity_subgroup_finite_index o e
  obtain ⟨R,near⟩ := finite_index_quasiconvex m (Cube.paritySubgroup o e)
  have qc : IsQuasiconvex m f.range R := (Cube.original_deck_range o e).symm ▸ near
  let _ : Group.FG f.range := (Group.fg_iff_subgroup_fg _).mpr (finite_generators m f.range R qc)
  let eq := MonoidHom.ofInjective (f := f) injective
  let _ : Group.FG (Deck (X := X) (o := o)) :=
    Group.fg_of_surjective (f := eq.symm.toMonoidHom) eq.symm.surjective
  obtain ⟨U,gen,⟨mark⟩⟩ := fg_marking (Deck (X := X) (o := o))
  let n := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  obtain ⟨K,geometry,induced⟩ := intrinsic_geometry_of_quasiconvex_range m n f injective C R hyp qc
  exact ⟨_,_,n,K,geometry,fun H ⟨Q,q⟩ => induced H Q q⟩

include geo sy ir in
set_option maxHeartbeats 1400000 in
theorem reached_hierarchy_intrinsic_marking (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw (Deck (X := X) (o := o))
    ∃ (U : Type) (gen : U → Deck (X := X) (o := o)) (n : Marking gen) (K Q S : ℕ),
      Rips.FourPoint (wordDistance n) K ∧
      (∀ i : ParityLabel e P, IsQuasiconvex n (Cube.parityPeripheral o e P i) Q) ∧
      ∀ j : ReachedStage Z o, IsQuasiconvex n (reachedStageImage Z o j) S := by
  let _ := WNPlane.projectLaw (Deck (X := X) (o := o))
  let _ := Cube.redLabelAction o e P
  obtain ⟨U,gen,n,K,geometry,induced⟩ := parity_deck_intrinsic_geometry e sy ir m C hyp
  let _ : Fintype (ParityLabel e P) := Fintype.ofFinite _
  let _ : Fintype (ReachedStage Z o) := Fintype.ofFinite _
  obtain ⟨Q,periph⟩ := uniform_qc n (Cube.parityPeripheral o e P) (by
    intro i
    exact induced _ (Cube.red_peripheral_word_quasiconvex o e P Z p geo.frameLoops
      m C geo.delta hyp geo.hyperbolic (Cube.parityCoset o e P i)))
  obtain ⟨S,stages⟩ := uniform_qc n (reachedStageImage Z o) (by
    intro j
    exact induced _ (separated_stage_quasiconvex Z e P p geo sy ir m C hyp j.val.root (chosenRoute Z o j)))
  exact ⟨_,_,n,K,Q,S,geometry,periph,stages⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_cut_peripheral_full
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_cut_peripheral_elliptic
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_hierarchy_intrinsic_marking
