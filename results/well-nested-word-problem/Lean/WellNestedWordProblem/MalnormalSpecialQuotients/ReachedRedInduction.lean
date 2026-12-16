import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedRedPresence
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinResidual

/-! Induction over the walls cut so far gives fullness and
peripheral ellipticity in every based stage. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a, ¬E a a)
local instance instDecidableEqHyperplane_wNMSQTReachedRedInduction : DecidableEq (Hyperplane X) := Classical.decEq _

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

include geo sy ir in
set_option maxHeartbeats 1600000 in
theorem infinite_stage_intersection_reaches_red (D : Finset (Hyperplane X)) :
    letI := Cube.redLabelAction o e P
    ∀ (t : Mask X) (root : FreeGroupoid (Stage Z D t))
      (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) (c : Coset P),
      Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓ (stageDeckHom Z root start).range :
        Subgroup _) → ReachedRed Z e P p root start c := by
  let _ := Cube.redLabelAction o e P
  induction D using Finset.induction_on with
  | empty =>
    intro t root start c _
    exact first_stage_reaches_red Z e P p sy ir root start c
  | @insert a D fresh ih =>
    suffices next : ∀ (t : Mask X) (j : ZMod 2)
        (root : FreeGroupoid (Stage Z (insert a D) (Function.update t a j)))
        (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) (c : Coset P),
        Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓ (stageDeckHom Z root start).range :
          Subgroup _) → ReachedRed Z e P p root start c by
      intro t
      have h := next t (t a)
      rw [Function.update_eq_self] at h
      exact h
    intro t j root start c large
    let parent := parentStageRoot Z fresh j root
    let route := parentStageRoute Z fresh j root start
    let u := parentStageSlice Z fresh j root
    let J := stageAmbientFunctor (D := insert a D) (t := Function.update t a j) Z
    let A := MulAction.stabilizer (Deck (X := X) (o := o)) c
    have r_eq : childStageRoute Z fresh j parent route u = start :=
      parent_child_route Z fresh j root start
    have range_eq := congrArg (fun r : AugmentedFoot Z (X := X) (o,0) ⟶ J.obj root =>
      (stageDeckHom Z root r).range) r_eq
    have child_big : Infinite (A ⊓ (stageDeckHom Z (childStageRoot Z fresh j parent u)
        (childStageRoute Z fresh j parent route u)).range : Subgroup _) :=
      (congrArg (fun H : Subgroup (Deck (X := X) (o := o)) => Infinite (A ⊓ H : Subgroup _)) range_eq).mpr large
    have inside : (stageDeckHom Z (childStageRoot Z fresh j parent u)
        (childStageRoute Z fresh j parent route u)).range ≤ (stageDeckHom Z parent route).range := by
      rw [(side_stage_transports_red Z fresh j parent route u).1]
      rintro g ⟨h,_,read⟩
      exact ⟨h,read⟩
    have refines := inf_le_inf (show A ≤ A from le_rfl) inside
    have parent_big : Infinite (A ⊓ (stageDeckHom Z parent route).range : Subgroup _) :=
      @Infinite.of_injective _ _ child_big (Subgroup.inclusion refines) (Subgroup.inclusion_injective refines)
    have seen := child_stage_reaches_red Z e P p geo sy ir parent route fresh j c u
      (ih t parent route c parent_big) child_big
    exact (congrArg (fun r : AugmentedFoot Z (X := X) (o,0) ⟶ J.obj root =>
      ReachedRed Z e P p root r c) r_eq).mp seen

variable {D : Finset (Hyperplane X)} {t : Mask X}
variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

include geo sy ir in
theorem all_stages_full :
    letI := Cube.redLabelAction o e P
    TreeFilling.Full (MulAction.stabilizer (Deck (X := X) (o := o)) : Coset P → Subgroup _)
      (stageDeckHom Z root start).range := by
  let _ := Cube.redLabelAction o e P
  apply TreeFilling.full_of_stabilizer_intersections
  intro c large
  exact reached_red_gives_fullness Z e P p sy ir root start geo.frameLoops c
    (infinite_stage_intersection_reaches_red Z e P p geo sy ir D t root start c large)

include geo sy ir in
theorem all_cuts_peripheral_elliptic (a : Hyperplane X) (c : Coset P) :
    letI := Cube.redLabelAction o e P
    Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓ (stageDeckHom Z root start).range :
      Subgroup _) →
    ∃ v : CutNode root (side Z a 0) (side Z a 1),
      ∀ g : End root, stageDeckHom Z root start g ∈ MulAction.stabilizer (Deck (X := X) (o := o)) c →
        move root (side Z a 0) (side Z a 1) g v = v := by
  let _ := Cube.redLabelAction o e P
  intro large
  obtain ⟨u,z,eq⟩ := infinite_stage_intersection_reaches_red Z e P p geo sy ir D t root start c large
  have faithful := stage_deck_injective Z (separated_overlap_faithful Z e P p geo sy ir) D t root start
  exact reached_peripheral_elliptic Z root start e P p sy ir geo.frameLoops faithful a c u (eq.symm ▸ z.property)

include geo sy ir in
theorem all_peripheral_stabilizers_elliptic (a : Hyperplane X) (c : Coset P) :
    letI := Cube.redLabelAction o e P
    MulAction.stabilizer (Deck (X := X) (o := o)) c ≤ (stageDeckHom Z root start).range →
    ∃ v : CutNode root (side Z a 0) (side Z a 1),
      ∀ g : End root, stageDeckHom Z root start g ∈ MulAction.stabilizer (Deck (X := X) (o := o)) c →
        move root (side Z a 0) (side Z a 1) g v = v := by
  let _ := Cube.redLabelAction o e P
  intro inside
  let A := MulAction.stabilizer (Deck (X := X) (o := o)) c
  cases finite_or_infinite A with
  | inl finite =>
    let _ : Finite A := finite
    let toArtin := (loops X o).subtype.comp (Cube.ambientDeckHom o)
    have deck_torsion_free := (Artin.good_subgroup toArtin
      (Subtype.val_injective.comp (Cube.ambient_deck_injective o sy ir)) (Artin.good_artin L E)).2
    let v := Classical.choice (cutting_tree Z root a).1.nonempty
    refine ⟨v,?_⟩
    intro g hg
    have tor := A.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨stageDeckHom Z root start g,hg⟩ : A))
    have trivial := deck_torsion_free _ tor
    have faithful := stage_deck_injective Z (separated_overlap_faithful Z e P p geo sy ir) D t root start
    have unit : g = 1 := faithful (trivial.trans (map_one _).symm)
    rw [unit]
    let _ := deckAction root (side Z a 0) (side Z a 1)
    exact one_smul (End root) v
  | inr infinite =>
    let _ : Infinite A := infinite
    let f : A → (A ⊓ (stageDeckHom Z root start).range : Subgroup _) :=
      fun g => ⟨g.val,g.property,inside g.property⟩
    have inject : Function.Injective f := fun x y eq =>
      Subtype.ext (congrArg (fun g : (A ⊓ (stageDeckHom Z root start).range : Subgroup _) => g.val) eq)
    have large := Infinite.of_injective f inject
    exact all_cuts_peripheral_elliptic Z e P p geo sy ir root start a c large

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.infinite_stage_intersection_reaches_red
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.all_stages_full
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.all_cuts_peripheral_elliptic
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.all_peripheral_stabilizers_elliptic
