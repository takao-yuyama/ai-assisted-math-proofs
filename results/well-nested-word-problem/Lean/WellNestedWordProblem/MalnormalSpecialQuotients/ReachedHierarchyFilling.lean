import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedHierarchyGeometry
import WellNestedWordProblem.CubicalGeometry.FillingSeparated

/-! One finite list of peripheral forbidden elements suffices for
every cut and every reached subgroup in the parity hierarchy. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth FillingWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WNPlane
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I T : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V} {ev : T → G}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

theorem finite_threshold_of_depth {A U J : Type} [GroupLaw A] {gen : U → A}
    (n : Marking gen) (edges : J → Subgroup A) (d : ℕ)
    (covers : ∀ j, FiniteTorsionCovers (edges j)) :
    ∃ K : (j : J) → FiniteIndexNormalSubgroup (edges j),
      ∀ {N : (j : J) → Subgroup (edges j)}, (∀ j, N j ≤ (K j).toSubgroup) → CubicalGeometry.Depth.FillingWords.Deep n N d := by
  classical
  choose bad outside bounded using fun j => finite_exclusions n (edges j) d
  choose K miss _ using fun j => covers j (bad j) (outside j)
  refine ⟨K,?_⟩
  intro N inside j h nonunit
  by_contra! small
  have h' : h.val ≠ 1 := fun eq => nonunit (Subtype.ext eq)
  exact miss j h.val (bounded j h.val h' small) (inside j h.property)

include geo sy ir in
set_option maxHeartbeats 1600000 in
theorem reached_hierarchy_survives_filling (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw (Deck (X := X) (o := o))
    let A := Cube.parityPeripheral o e P
    let faithful := separated_overlap_faithful Z e P p geo sy ir
    letI (j : ReachedCut Z o) := reachedCutAction Z o j faithful
    ∃ U : (i : ParityLabel e P) → FiniteIndexNormalSubgroup (A i),
      ∀ {N : (i : ParityLabel e P) → Subgroup (A i)}, (∀ i, (N i).Normal) →
        (∀ i, N i ≤ (U i).toSubgroup) →
        let π := QuotientGroup.mk' (Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations A N))
        (∀ j : ReachedStage Z o,
          (π.subgroupMap (reachedStageImage Z o j)).ker =
            Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.inducedRelations A N (reachedStageImage Z o j))) ∧
        ∀ j : ReachedCut Z o, TreeFilling.SplittingImage (π.subgroupMap (reachedStageImage Z o j.stage))
          (reachedCutGraph Z o j) := by
  let _ := WNPlane.projectLaw (Deck (X := X) (o := o))
  let H := reachedStageImage Z o
  let A := Cube.parityPeripheral o e P
  let faithful := separated_overlap_faithful Z e P p geo sy ir
  let _ (j : ReachedCut Z o) := reachedCutAction Z o j faithful
  let _ : Fintype (ParityLabel e P) := Fintype.ofFinite _
  let _ : Fintype (ReachedStage Z o) := Fintype.ofFinite _
  let _ : Fintype (ReachedCut Z o) := Fintype.ofFinite _
  obtain ⟨U,gen,n,K,Q,S,hyper,periph,stages⟩ := reached_hierarchy_intrinsic_marking Z e P p geo sy ir m C hyp
  let am := Cube.parity_peripheral_almost_malnormal o e P sy ir geo.cosetsSeparated
  let full := reached_cut_peripheral_full Z e P p geo sy ir
  obtain ⟨d₁,compatible⟩ := CubicalGeometry.Depth.FillingWords.compatible_kernel_depth (m := n) K Q S hyper periph stages am
  let base (j : ReachedCut Z o) : ReachedCutVertex Z o j :=
    Classical.choice (reached_cut_is_tree Z o j).1.nonempty
  obtain ⟨d₂,split⟩ := TreeFilling.hierarchy_splittings (m := n) K Q S hyper periph
    (fun j : ReachedCut Z o => stages j.stage) am (ReachedCutVertex Z o) (reachedCutGraph Z o) base
    (reached_cut_is_tree Z o) (fun j => reached_cut_preserves Z o j faithful)
    (fun j => reached_cut_safe Z o j faithful) (fun j => full j.stage)
    (reached_cut_peripheral_elliptic Z e P p geo sy ir)
  let embed := (loops X o).subtype.comp (Cube.ambientDeckHom o)
  have injective : Function.Injective embed :=
    Subtype.val_injective.comp (Cube.ambient_deck_injective (X := X) o sy ir)
  have covers (i : ParityLabel e P) : FiniteTorsionCovers (A i) :=
    FiniteTorsionCovers.pullback (embed.comp (A i).subtype)
      (injective.comp (A i).subtype_injective) (Artin.covers E)
  obtain ⟨B,depth⟩ := finite_threshold_of_depth n A (max d₁ d₂) covers
  refine ⟨B,?_⟩
  intro N normal small π
  have deep := depth small
  refine ⟨?_,fun j => (split normal (deep.mono (le_max_right _ _)) j).2⟩
  intro j
  have restrict := compatible normal (deep.mono (le_max_left _ _)) (fun j i x live h _ => full j i x live h) j
  rw [←restrict]
  ext h
  exact (show (π.subgroupMap (H j) h = 1) ↔ h.val ∈ Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations A N)
    from Subtype.ext_iff.trans (QuotientGroup.eq_one_iff h.val))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_hierarchy_survives_filling
