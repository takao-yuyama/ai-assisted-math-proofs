import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartLift
import WellNestedWordProblem.MalnormalSpecialQuotients.OrderComparisonAt
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedPeripheralSubgroups
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonStabilizerTransport

/-! A red component represents the same subgroup in every stage
where it is reached. Its stabilizer is elliptic in the next cut. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X}
variable (i : I)

def redStageOrderIso :
    {x : Stage Z D t // peripheralSide Z i x} ≃o {x : Stage Z ∅ 0 // peripheralSide Z i x} where
  toFun x := ⟨uncutCell Z x.val,by
    obtain ⟨A,shape⟩ := x.property
    exact ⟨A,(uncut_cell_value Z x.val).trans shape⟩⟩
  invFun y :=
    ⟨⟨y.val.val,by
      obtain ⟨A,shape⟩ := y.property
      rw [shape]
      trivial⟩,y.property⟩
  left_inv x := Subtype.ext (Subtype.ext (uncut_cell_value Z x.val))
  right_inv y := Subtype.ext (Subtype.ext (uncut_cell_value Z _))
  map_rel_iff' := by
    intro x y
    change Cell.Face Z (uncutCell Z x.val).val (uncutCell Z y.val).val ↔ Cell.Face Z x.val.val y.val.val
    rw [uncut_cell_value,uncut_cell_value]

def redStageEquivalence :
    FreeGroupoid {x : Stage Z D t // peripheralSide Z i x} ≌
      FreeGroupoid {x : Stage Z ∅ 0 // peripheralSide Z i x} :=
  let φ := redStageOrderIso (D := D) (t := t) Z i
  ChamberPaths.twoMaps φ.monotone.functor φ.symm.monotone.functor
    (fun x => le_of_eq (φ.symm_apply_apply x)) (fun y => le_of_eq (φ.apply_symm_apply y))

def redStageAmbientComparison :
    (redStageEquivalence (D := D) (t := t) Z i).functor ⋙ fromPart (peripheralSide Z i) ≅
      fromPart (peripheralSide (D := D) (t := t) Z i) ⋙ stageAmbientFunctor Z := by
  let A := {x : Stage Z D t // peripheralSide Z i x}
  let B := {x : Stage Z ∅ 0 // peripheralSide Z i x}
  let P : A ⥤ B := (redStageOrderIso (D := D) (t := t) Z i).monotone.functor
  let M : A ⥤ Stage Z D t := (show Monotone (Subtype.val : A → Stage Z D t) from fun _ _ h => h).functor
  let N : B ⥤ Stage Z ∅ 0 := (show Monotone (Subtype.val : B → Stage Z ∅ 0) from fun _ _ h => h).functor
  let J := (uncut_cell_monotone (D := D) (t := t) Z).functor
  exact ChamberPaths.orderCompositionIso M J P N (fun _ => le_rfl)

theorem red_stage_comparison_hom (x : {z : Stage Z D t // peripheralSide Z i z}) :
    (redStageAmbientComparison Z i).hom.app (FreeGroupoid.mk x) =
      𝟙 (FreeGroupoid.mk (uncutCell Z x.val)) := by
  let A := {y : Stage Z D t // peripheralSide Z i y}
  let B := {y : Stage Z ∅ 0 // peripheralSide Z i y}
  let P : A ⥤ B := (redStageOrderIso (D := D) (t := t) Z i).monotone.functor
  let M : A ⥤ Stage Z D t := (show Monotone (Subtype.val : A → Stage Z D t) from fun _ _ h => h).functor
  let N : B ⥤ Stage Z ∅ 0 := (show Monotone (Subtype.val : B → Stage Z ∅ 0) from fun _ _ h => h).functor
  let J := (uncut_cell_monotone (D := D) (t := t) Z).functor
  have same : (P ⋙ N).obj x = (M ⋙ J).obj x := rfl
  exact (ChamberPaths.order_composition_hom_at_eq M J P N (fun _ => le_rfl) x same).trans (eqToHom_refl _ _)

variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

def redStageAmbientLift (u : Slice (peripheralSide Z i) root) :
    Slice (peripheralSide (D := ∅) (t := 0) Z i) (AugmentedFoot Z (X := X) (o,0)) :=
  let base := localBase (peripheralSide Z i) root u
  pointAt _ (AugmentedFoot Z (o,0)) ((redStageEquivalence Z i).functor.obj base)
    ((start ≫ (stageAmbientFunctor Z).map u.val.route) ≫ (redStageAmbientComparison Z i).inv.app base)

theorem red_stage_ambient_read (u : Slice (peripheralSide Z i) root) :
    (redStageAmbientLift Z i root start u).val =
      ⟨uncutCell Z u.val.face,start ≫ (stageAmbientFunctor Z).map u.val.route⟩ := by
  let σ := redStageAmbientComparison (D := D) (t := t) Z i
  let x := localBase (peripheralSide Z i) root u
  have hom_fixed : (σ.app x).hom = 𝟙 (FreeGroupoid.mk (uncutCell Z u.val.face)) :=
    red_stage_comparison_hom Z i (projected (peripheralSide Z i) root u)
  let point := FreeGroupoid.mk (uncutCell Z u.val.face)
  have cancel : σ.inv.app x ≫ σ.hom.app x = 𝟙 point := (σ.app x).inv_hom_id
  have read := congrArg (fun h : point ⟶ point => σ.inv.app x ≫ h) hom_fixed
  have inv_fixed : σ.inv.app x = 𝟙 point :=
    (Category.comp_id (σ.inv.app x)).symm.trans (read.symm.trans cancel)
  let r : AugmentedFoot Z (X := X) (o,0) ⟶ point := start ≫ (stageAmbientFunctor Z).map u.val.route
  have eq : r ≫ σ.inv.app x = r := (congrArg (r ≫ ·) inv_fixed).trans (Category.comp_id r)
  exact congrArg (Site.mk (uncutCell Z u.val.face)) eq

theorem red_stage_range_projects (u : Slice (peripheralSide Z i) root) :
    (basedInclusion (peripheralSide Z i) root u).range.map (stageDeckHom Z root start) =
      ((basedInclusion (peripheralSide Z i) (AugmentedFoot Z (o,0)) (redStageAmbientLift Z i root start u)).range).map
        (projectedDeckEquiv Z).toMonoidHom := by
  let r := localBase (peripheralSide Z i) root u
  let R := redStageEquivalence (D := D) (t := t) Z i
  let S := fromPart (peripheralSide (D := D) (t := t) Z i)
  let F := fromPart (peripheralSide (D := ∅) (t := 0) Z i)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let σ := redStageAmbientComparison (D := D) (t := t) Z i
  have read := Frames.based_range_comparison R F S J σ (x := r) u.val.route start
  rw [stageDeckHom,←Subgroup.map_map]
  exact congrArg (fun H => H.map (projectedDeckEquiv Z).toMonoidHom) read

variable {G : Type} [GroupLaw G] [Fintype L] [Finite V]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i, Finite (Z i).W]

theorem reached_red_peripheral_comap (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (faithful : Function.Injective (stageDeckHom Z root start))
    (c : Coset P) (u : Slice (peripheralSide Z c.label) root)
    (marked : ∃ R : RedCube (Z c.label),
      (redStageAmbientLift Z c.label root start u).val.face = originalRed Z c.label R ∧
      Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) (redStageAmbientLift Z c.label root start u).val)) :
    letI := Cube.redLabelAction o e P
    (MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) c).comap (stageDeckHom Z root start) ≤
      (basedInclusion (peripheralSide Z c.label) root u).range := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Coset P) := Cube.redLabelAction o e P
  let w : RedElevation e P Z p c := ⟨(redStageAmbientLift Z c.label root start u).val,marked⟩
  have here : redRoutedSlice Z e P p c w = redStageAmbientLift Z c.label root start u := Subtype.ext rfl
  have carries := red_elevation_carries_stabilizer Z e P p sy ir loops_at c w
  rw [here,←red_stage_range_projects Z c.label root start u] at carries
  intro g h
  obtain ⟨k,hk,read⟩ := carries h
  exact faithful read ▸ hk

theorem reached_peripheral_elliptic (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (faithful : Function.Injective (stageDeckHom Z root start)) (a : Hyperplane X)
    (c : Coset P) (u : Slice (peripheralSide Z c.label) root)
    (marked : ∃ R : RedCube (Z c.label),
      (redStageAmbientLift Z c.label root start u).val.face = originalRed Z c.label R ∧
      Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) (redStageAmbientLift Z c.label root start u).val)) :
    letI := Cube.redLabelAction o e P
    ∃ v : CutNode root (side Z a 0) (side Z a 1),
      ∀ g : End root, stageDeckHom Z root start g ∈ MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) c →
        move root (side Z a 0) (side Z a 1) g v = v := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Coset P) := Cube.redLabelAction o e P
  have in_range := reached_red_peripheral_comap Z root start e P p sy ir loops_at faithful c u marked
  obtain ⟨v,fixes⟩ := peripheral_elliptic Z root a c.label u
  exact ⟨v,fun g h => fixes g (in_range h)⟩

theorem reached_peripheral_fixes_middle (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (faithful : Function.Injective (stageDeckHom Z root start)) (a : Hyperplane X)
    (c : Coset P) (u : Slice (peripheralSide Z c.label) root)
    (marked : ∃ R : RedCube (Z c.label),
      (redStageAmbientLift Z c.label root start u).val.face = originalRed Z c.label R ∧
      Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) (redStageAmbientLift Z c.label root start u).val)) :
    letI := Cube.redLabelAction o e P
    ∃ w : Slice (fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x) root,
      ∀ g : End root,
        stageDeckHom Z root start g ∈ MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) c →
        move root (side Z a 0) (side Z a 1) g (overlapMiddle root (side Z a 0) (side Z a 1) w) =
          overlapMiddle root (side Z a 0) (side Z a 1) w := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (Coset P) := Cube.redLabelAction o e P
  let R (x : Stage Z D t) := side Z a 0 x ∧ side Z a 1 x
  have both : ∀ x, peripheralSide Z c.label x → R x := by
    rintro x ⟨A,shape⟩
    change Cell.allowed Z _ _ x.val ∧ Cell.allowed Z _ _ x.val
    rw [shape]
    exact ⟨trivial,trivial⟩
  let w : Slice R root := ⟨u.val,both _ u.property⟩
  refine ⟨w,fun g h => ?_⟩
  have in_range := reached_red_peripheral_comap Z root start e P p sy ir loops_at faithful c u marked h
  have hit := (fixes_part (peripheralSide Z c.label) root g u).mpr in_range
  exact congrArg CutGraph.Point.middle (fixed_larger root both u g hit)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_peripheral_elliptic
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_peripheral_fixes_middle
