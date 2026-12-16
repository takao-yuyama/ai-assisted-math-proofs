import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedHierarchySides
import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalInducedFilling
import WellNestedWordProblem.CubicalGeometry.FillingMarkedAuxiliaries
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexLocalModel

/-! One simultaneous threshold gives the filled trees, the
quasiconvexity of all images, and a common normal cover with
almost malnormal edge groups and virtually free terminal groups. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth FillingWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section

variable {G L V I T : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {ev : T → G}
variable (Z : I → Peripheral X) (o : V) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a, ¬E a a)
local instance instFintypeHyperplane_wNMSQTReachedFilledHierarchy : Fintype (Hyperplane X) := Fintype.ofFinite _

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

abbrev AuxiliaryIndex := ReachedStage Z o ⊕ ReachedMiddle Z o

def reachedAuxiliaryGroup : AuxiliaryIndex Z o → Subgroup (Deck (X := X) o)
  | .inl j => reachedStageImage Z o j
  | .inr j => reachedMiddleImage Z o j

variable {A : Type} [Group A]

structure FilledHierarchyData (faithful : OverlapFaithful Z o)
    (π : Deck (X := X) o →* A) (M : Subgroup (Deck (X := X) o)) : Prop where
  kernel_in_cover : π.ker ≤ M
  geometry :
    letI := WNPlane.projectLaw A
    ∃ (U : Type) (gen : U → A) (n : Marking gen) (δ R : ℕ),
      Rips.FourPoint (wordDistance n) δ ∧
      ∀ j : AuxiliaryIndex Z o, SetConvex (wordDistance n) ((reachedAuxiliaryGroup Z o j).map π : Set A) R
  almost_malnormal :
    let ρ := π.subgroupMap M
    ∀ j : ReachedMiddle Z o, ∀ g : M.map π,
      Infinite (((reachedMiddleImage Z o j).subgroupOf M).map ρ ⊓
        (((reachedMiddleImage Z o j).subgroupOf M).map ρ).map (MulAut.conj g).toMonoidHom : Subgroup _) →
      g ∈ ((reachedMiddleImage Z o j).subgroupOf M).map ρ
  cut_trees : ∀ j : ReachedCut Z o,
    letI := reachedCutAction Z o j faithful
    TreeFilling.SplittingImage (π.subgroupMap (reachedStageImage Z o j.stage)) (reachedCutGraph Z o j)
  terminal :
    ∀ j : ReachedStage Z o, j.val.cuts = Finset.univ →
      VirtualFiniteSpecialModel ((reachedStageImage Z o j).map π)

include geo sy ir in
set_option maxHeartbeats 2400000 in
theorem reached_hierarchy_after_peripherally_finite_fillings (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw (Deck (X := X) o)
    let faithful := separated_overlap_faithful Z e P p geo sy ir
    let B := Cube.parityPeripheral o e P
    ∃ (M : FiniteIndexNormalSubgroup (Deck (X := X) o)) (U : (i : ParityLabel e P) → FiniteIndexNormalSubgroup (B i)),
      ∀ (N : (i : ParityLabel e P) → Subgroup (B i)), (∀ i, (N i).Normal) → (∀ i, (N i).FiniteIndex) →
        (∀ i, N i ≤ (U i).toSubgroup) →
        FilledHierarchyData Z o faithful (QuotientGroup.mk' (Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations B N))) M.toSubgroup := by
  let _ := WNPlane.projectLaw (Deck (X := X) o)
  let _ := Cube.redLabelAction o e P
  let faithful := separated_overlap_faithful Z e P p geo sy ir
  let B := Cube.parityPeripheral o e P
  let f := originalDeckHom X o e
  let _ : Fintype (ParityLabel e P) := Fintype.ofFinite _
  let _ : Fintype (ReachedMiddle Z o) := Fintype.ofFinite _
  let _ : Fintype (AuxiliaryIndex Z o) := Fintype.ofFinite _
  have model : FiniteSpecialModel G := ⟨L,V,inferInstance,inferInstance,E,sy,ir,X,o,⟨e⟩⟩
  let embed := (loops X o).subtype.comp (Cube.ambientDeckHom o)
  have embed_injective : Function.Injective embed :=
    Subtype.val_injective.comp (Cube.ambient_deck_injective (X := X) o sy ir)
  have deck_cover := FiniteTorsionCovers.pullback embed embed_injective (Artin.covers E)
  have covers (i : ParityLabel e P) : FiniteTorsionCovers (B i) :=
    FiniteTorsionCovers.pullback (B i).subtype (B i).subtype_injective deck_cover
  let H := reachedAuxiliaryGroup Z o
  let edges := reachedMiddleImage Z o
  have edgeGeometry (j : ReachedMiddle Z o) : ∃ Q, IsQuasiconvex m ((edges j).map f) Q :=
    reached_middle_word_quasiconvex Z o e P p geo sy ir m C hyp j
  have edge_separable (j : ReachedMiddle Z o) : Separates (edges j) := by
    obtain ⟨Q,qc⟩ := edgeGeometry j
    apply separable_pullback f (e.symm.injective.comp (Cube.ambient_deck_injective (X := X) o sy ir))
    exact (quasiconvex_special_subgroup m model C Q hyp ((edges j).map f) qc).2
  obtain ⟨U₀,_,mark,K,hyper,induced⟩ := parity_deck_intrinsic_geometry e sy ir m C hyp
  have periph (i : ParityLabel e P) : ∃ Q, IsQuasiconvex mark (B i) Q :=
    induced _ (Cube.red_peripheral_word_quasiconvex o e P Z p geo.frameLoops
      m C geo.delta hyp geo.hyperbolic (Cube.parityCoset o e P i))
  have aux_convex (j : AuxiliaryIndex Z o) : ∃ Q, IsQuasiconvex mark (H j) Q := by
    rcases j with j|j
    · exact induced _ (separated_stage_quasiconvex Z e P p geo sy ir m C hyp j.val.root (chosenRoute Z o j))
    · exact induced _ (edgeGeometry j)
  have full (j : AuxiliaryIndex Z o) : TreeFilling.Full B (H j) := by
    rcases j with j|j
    · exact reached_cut_peripheral_full Z e P p geo sy ir j
    · intro i x large n
      exact reached_middle_full Z o e P p geo sy ir j (Cube.parityCoset o e P i) x large n
  have tf := (Artin.good_subgroup embed embed_injective (Artin.good_artin L E)).2
  obtain ⟨M,_,mal⟩ := simultaneous_malnormal mark K hyper edges
    (fun j => aux_convex (.inr j)) edge_separable (FiniteIndexNormalSubgroup.ofSubgroup ⊤)
    (fun g _ => tf g)
  let _ : M.toSubgroup.Normal := M.isNormal'
  let _ : M.toSubgroup.FiniteIndex := M.isFiniteIndex'
  let am := Cube.parity_peripheral_almost_malnormal o e P sy ir geo.cosetsSeparated
  obtain ⟨S,qP⟩ := uniform_qc mark B periph
  obtain ⟨R,qH⟩ := uniform_qc mark H aux_convex
  obtain ⟨a,split⟩ := reached_hierarchy_survives_filling Z e P p geo sy ir m C hyp
  obtain ⟨b,geometry⟩ := CubicalGeometry.Depth.FillingWords.finite_marked_quotients_with_auxiliaries B H mark K S R hyper qP qH am full covers
  obtain ⟨c,restriction⟩ := Cover.restricted_auxiliary_fillings M.toSubgroup B edges mark K hyper
    periph (fun j => aux_convex (.inr j)) am (fun j => full (.inr j)) mal
      (FiniteTorsionCovers.pullback M.toSubgroup.subtype M.toSubgroup.subtype_injective deck_cover)
  refine ⟨M,fun i => a i ⊓ b i ⊓ c i,?_⟩
  intro N normal finite small
  let N₀ := Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations B N)
  let π := QuotientGroup.mk' N₀
  have suba (i : ParityLabel e P) : N i ≤ (a i).toSubgroup := fun _ h => (small i h).1.1
  have subb (i : ParityLabel e P) : N i ≤ (b i).toSubgroup := fun _ h => (small i h).1.2
  have subc (i : ParityLabel e P) : N i ≤ (c i).toSubgroup := fun _ h => (small i h).2
  obtain ⟨ker,trees⟩ := split normal suba
  obtain ⟨keep,edge⟩ := restriction N normal finite subc
  refine ⟨keep,geometry N normal finite subb,edge,trees,?_⟩
  intro j last
  rcases j with ⟨⟨D,t,r⟩,reachable⟩
  change D = Finset.univ at last
  subst D
  let j : ReachedStage Z o := ⟨⟨Finset.univ,t,r⟩,reachable⟩
  let route := chosenRoute Z o j
  let _ (i : ParityLabel e P) := normal i
  let _ (i : ParityLabel e P) := finite i
  have finite_peripherals (i : ParityLabel e P) : Finite ((π.comp (B i).subtype).range) :=
    CubicalGeometry.Depth.FillingWords.peripheral_image_finite_of_filling B N π (QuotientGroup.ker_mk' _) i
  have terminal_model := (terminal_induced_filling_models Z e P p geo sy ir r route π N finite_peripherals (ker j)).2
  exact model_transport (MulEquiv.subgroupCongr (MonoidHom.range_comp π (stageDeckHom Z r route))) terminal_model

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_hierarchy_after_peripherally_finite_fillings
