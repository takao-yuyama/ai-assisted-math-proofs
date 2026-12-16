import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonRedRoutes
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotPeripheralElliptic
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotActualPeripheralIncidence

/-! The red elevation detected by fullness is present in the actual
lifted common component, with its original peripheral coset. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory
variable {C : Type} [Preorder C] {r : FreeGroupoid C}

theorem site_with_face_equality (u : Site r) {c : C} (same : u.face = c) :
    (⟨c,u.route ≫ eqToHom (congrArg FreeGroupoid.mk same)⟩ : Site r) = u := by
  rcases u with ⟨x,route⟩
  change x = c at same
  subst c
  change (⟨x,route ≫ 𝟙 _⟩ : Site r) = ⟨x,route⟩
  rw [Category.comp_id]

end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
variable (fresh : a ∉ D)

private abbrev common (a : Hyperplane X) :=
  fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

def ambientSiteFromStage (u : Site root) : AugmentedSite Z (o,0) :=
  ⟨uncutCell Z u.face,start ≫ (stageAmbientFunctor Z).map u.route⟩

theorem read_reached_red_face
    (u : Slice (common (D := D) (t := t) Z a) root) (i : I) (A : RedCube (Z i))
    (last : AugmentedFoot Z (X := X) (o,0) ⟶ FreeGroupoid.mk (originalRed Z i A))
    (connected : Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y)
      (flattenCommonLift Z root start fresh u) (flatCommonRedLift Z fresh i A last)) :
    ∃ v : Slice (common (D := D) (t := t) Z a) root,
      inPart (common Z a) root v = inPart (common Z a) root u ∧
      v.val.face = (commonRedCell (a := a) Z i A).val ∧ ambientSiteFromStage Z root start v.val = ⟨originalRed Z i A,last⟩ := by
  obtain ⟨q,written⟩ := read_common_red_path Z fresh root start u i A last connected
  let P := common (D := D) (t := t) Z a
  let S := fromPart P
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let v := pointAt P root (FreeGroupoid.mk (commonRedCell Z i A)) (u.val.route ≫ S.map q)
  refine ⟨v,((component_iff P root).mpr ⟨q,rfl⟩).symm,rfl,?_⟩
  have route : start ≫ J.map (u.val.route ≫ S.map q) = last := by
    have expanded := congrArg (start ≫ ·) (J.map_comp u.val.route (S.map q))
    exact expanded.trans ((Category.assoc start (J.map u.val.route) (J.map (S.map q))).symm.trans written)
  exact congrArg (Site.mk (originalRed Z i A)) route

variable {G : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i, Finite (Z i).W]

include fresh in
theorem actual_middle_red_slice
    (geo : ArtinWall.SeparatedGeometry X o e P Z p)
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (u : Slice (common (D := D) (t := t) Z a) root) (c : Coset P) :
    letI := Cube.redLabelAction o e P
    Infinite (MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) c ⊓
      (cutStabilizer root (side Z a 0) (side Z a 1) (overlapMiddle root (side Z a 0) (side Z a 1) u)).map
        (stageDeckHom Z root start) : Subgroup _) →
    ∃ v : Slice (common (D := D) (t := t) Z a) root,
      inPart (common Z a) root v = inPart (common Z a) root u ∧
      peripheralSide Z c.label v.val.face ∧
      ∃ w : RedElevation e P Z p c, ambientSiteFromStage Z root start v.val = w.val := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Coset P) := Cube.redLabelAction o e P
  intro large
  obtain ⟨w,connected⟩ := actual_middle_contains_red_elevation Z e P p geo sy ir root start fresh u c large
  obtain ⟨A,shape,_⟩ := w.property
  let last := w.val.route ≫ eqToHom (congrArg FreeGroupoid.mk shape)
  have match_ : flatCommonRedLift Z fresh c.label A last =
      (redFlatOfElevation e P Z p (D := D) (t := t) (a := a) c w).val :=
    Subtype.ext (site_with_face_equality w.val shape)
  rw [←match_] at connected
  obtain ⟨v,same,red,read⟩ := read_reached_red_face Z root start fresh u c.label A last connected
  refine ⟨v,same,⟨A,congrArg Subtype.val red⟩,w,?_⟩
  exact read.trans (site_with_face_equality w.val shape)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_middle_red_slice
