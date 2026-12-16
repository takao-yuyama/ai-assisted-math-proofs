import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartLift
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonStabilizerTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.NaturalPathReturn

/-! A red face reached in a flat edge component can be read back
in the actual common side with exactly the same ambient route. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (fresh : a ∉ D)

private abbrev common (a : Hyperplane X) :=
  fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

def flatCommonRedLift (i : I) (A : RedCube (Z i))
    (route : AugmentedFoot Z (X := X) (o,0) ⟶ FreeGroupoid.mk (originalRed Z i A)) :
    FlatLift (D := D) (t := t) (a := a) (o := o) Z :=
  pointAt (isFlatCommonFace (D := D) (t := t) (a := a) Z) (AugmentedFoot Z (o,0))
    ((realizedCommonEquivalence Z fresh).functor.obj (FreeGroupoid.mk (commonRedCell Z i A))) route

theorem read_common_red_path (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
    (u : Slice (common (D := D) (t := t) Z a) root) (i : I) (A : RedCube (Z i))
    (last : AugmentedFoot Z (X := X) (o,0) ⟶ FreeGroupoid.mk (originalRed Z i A))
    (connected : Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y)
      (flattenCommonLift Z root start fresh u) (flatCommonRedLift Z fresh i A last)) :
    ∃ p : localBase (common Z a) root u ⟶ FreeGroupoid.mk (commonRedCell Z i A),
      (start ≫ (stageAmbientFunctor Z).map u.val.route) ≫
        (fromPart (common Z a) ⋙ stageAmbientFunctor Z).map p = last := by
  let b := AugmentedFoot Z (X := X) (o,0)
  let T := isFlatCommonFace (D := D) (t := t) (a := a) Z
  let R := realizedCommonEquivalence (t := t) Z fresh
  let F := fromPart T
  let S := fromPart (common (D := D) (t := t) Z a)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let σ := commonAmbientComparison (t := t) Z fresh
  let base := localBase (common Z a) root u
  let final := FreeGroupoid.mk (commonRedCell (D := D) (t := t) (a := a) Z i A)
  have same : inPart T b (flattenCommonLift Z root start fresh u) =
      inPart T b (flatCommonRedLift Z fresh i A last) := Quot.eqvGen_sound connected
  obtain ⟨q,read⟩ := (component_iff T b).mp same
  have eq : ((start ≫ J.map u.val.route) ≫ σ.inv.app base) ≫ F.map q = last :=
    read
  have returned := Frames.lift_route_of_flattening R F S J σ (x := base) (y := final)
    (start ≫ J.map u.val.route) last q eq
  obtain ⟨p,agrees⟩ := returned
  refine ⟨p,agrees.trans ?_⟩
  have fixed : σ.hom.app final = 𝟙 (FreeGroupoid.mk (originalRed Z i A)) :=
    common_red_comparison Z fresh i A
  exact (congrArg (last ≫ ·) fixed).trans (Category.comp_id last)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.read_common_red_path
