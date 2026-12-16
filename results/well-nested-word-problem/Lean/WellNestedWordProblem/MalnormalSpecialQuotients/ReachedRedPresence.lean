import WellNestedWordProblem.MalnormalSpecialQuotients.ActualSideRedPresence
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSideRedTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSideStabilizerTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSeparatedCuts

/-! Infinite intersection with a stage group is witnessed by a
red elevation in that stage, with its original ambient path. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph

variable {C : Type} [Preorder C] (root : FreeGroupoid C) (P Q : C → Prop)

theorem left_component_of_incidence (u : Slice P root) (w : Slice (fun x => P x ∧ Q x) root)
    (adj : (Cut root P Q).Adj (.left (inPart P root u)) (overlapMiddle root P Q w)) :
    inPart P root u = inPart P root ⟨w.val,w.property.1⟩ := by
  have read {v z : CutNode root P Q} (edge : (Cut root P Q).Adj v z)
      (c : Components (pull root P)) (k : Overlap (pull root P) (pull root Q))
      (h : v = .left c) (q : z = .middle k) : c = leftSide (pull root P) (pull root Q) k := by
    cases edge with
    | left z => exact (Point.left.inj h).symm.trans (congrArg _ (Point.middle.inj q))
    | right z => cases h
    | fromLeft z => cases h
    | fromRight z => cases h
  exact read adj _ _ rfl rfl

theorem right_component_of_incidence (u : Slice Q root) (w : Slice (fun x => P x ∧ Q x) root)
    (adj : (Cut root P Q).Adj (.right (inPart Q root u)) (overlapMiddle root P Q w)) :
    inPart Q root u = inPart Q root ⟨w.val,w.property.2⟩ := by
  have read {v z : CutNode root P Q} (edge : (Cut root P Q).Adj v z)
      (c : Components (pull root Q)) (k : Overlap (pull root P) (pull root Q))
      (h : v = .right c) (q : z = .middle k) : c = rightSide (pull root P) (pull root Q) k := by
    cases edge with
    | left z => cases h
    | right z => exact (Point.right.inj h).symm.trans (congrArg _ (Point.middle.inj q))
    | fromLeft z => cases h
    | fromRight z => cases h
  exact read adj _ _ rfl rfl

end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a, ¬E a a)
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTReachedRedPresence : DecidableEq (Hyperplane X) := Classical.decEq _

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

def ReachedRed (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) (c : Coset P) : Prop :=
  ∃ u : Slice (peripheralSide Z c.label) root, ∃ w : RedElevation e P Z p c,
    (redStageAmbientLift Z c.label root start u).val = w.val

omit [Fintype I] in
include sy ir in
theorem reached_red_gives_fullness (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e)) (c : Coset P)
    (seen : ReachedRed Z e P p root start c) :
    letI := Cube.redLabelAction o e P
    MulAction.stabilizer (Deck (X := X) (o := o)) c ≤ (stageDeckHom Z root start).range := by
  let _ := Cube.redLabelAction o e P
  obtain ⟨u,w,h⟩ := seen
  have eq : redRoutedSlice Z e P p c w = redStageAmbientLift Z c.label root start u :=
    Subtype.ext h.symm
  have f := red_elevation_carries_stabilizer Z e P p sy ir loops_at c w
  rw [eq,←red_stage_range_projects Z c.label root start u] at f
  intro g hg
  obtain ⟨x,_,read⟩ := f hg
  exact ⟨x,read⟩

private def uncutStageOrderIso (t : Mask X) : Stage Z ∅ t ≃o Stage Z ∅ 0 where
  toFun := uncutCell Z
  invFun x := ⟨x.val,by
    cases h : x.val with
    | inl C => exact (original (t := t) Z C).property
    | inr R => trivial⟩
  left_inv x := Subtype.ext (uncut_cell_value Z x)
  right_inv x := Subtype.ext (uncut_cell_value Z _)
  map_rel_iff' := by
    intro x y
    change Cell.Face Z (uncutCell Z x).val (uncutCell Z y).val ↔ Cell.Face Z x.val y.val
    rw [uncut_cell_value,uncut_cell_value]

omit [Fintype I] in
include sy ir in
theorem first_stage_reaches_red (root : FreeGroupoid (Stage Z ∅ t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) (c : Coset P) :
    ReachedRed Z e P p root start c := by
  obtain ⟨x,inside⟩ := peripheral_support_nonempty X o e P Z p c
  obtain ⟨u,tag,_⟩ := peripheral_vertex e P Z p sy ir c x inside
  let w : RedElevation e P Z p c := ⟨u,peripheral_vertex_in_elevation e P Z p tag⟩
  let φ := uncutStageOrderIso Z t
  let R := ChamberPaths.twoMaps φ.monotone.functor φ.symm.monotone.functor
    (fun x => le_of_eq (φ.symm_apply_apply x)) (fun y => le_of_eq (φ.apply_symm_apply y))
  let F := stageAmbientFunctor (D := ∅) (t := t) Z
  let face := φ.symm w.val.face
  have same : w.val.face = uncutCell Z face := (φ.apply_symm_apply w.val.face).symm
  let last := w.val.route ≫ eqToHom (congrArg FreeGroupoid.mk same)
  let q : R.functor.obj root ⟶ R.functor.obj (FreeGroupoid.mk face) := Groupoid.inv start ≫ last
  let r := R.fullyFaithfulFunctor.preimage q
  have is_red : peripheralSide Z c.label face := by
    obtain ⟨A,h,_⟩ := w.property
    have value : face.val = w.val.face.val :=
      (uncut_cell_value Z face).symm.trans (congrArg Subtype.val same).symm
    exact ⟨A,value.trans (congrArg Subtype.val h)⟩
  let y : Slice (peripheralSide Z c.label) root := ⟨⟨face,r⟩,is_red⟩
  refine ⟨y,w,(red_stage_ambient_read Z c.label root start y).trans ?_⟩
  have route_eq : start ≫ F.map r = last := by
    have read : F.map r = Groupoid.inv start ≫ last := R.fullyFaithfulFunctor.map_preimage q
    exact (congrArg (start ≫ ·) read).trans ((Category.assoc start (Groupoid.inv start) last).symm.trans
      ((congrArg (· ≫ last) (Groupoid.comp_inv start)).trans (Category.id_comp last)))
  exact (congrArg (Site.mk (uncutCell Z face)) route_eq).trans (site_with_face_equality w.val same)

include geo sy ir in
set_option maxHeartbeats 1400000 in
theorem child_stage_reaches_red
    (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
    (fresh : a ∉ D) (j : ZMod 2) (c : Coset P)
    (u : Slice (side Z a j) root) (parent : ReachedRed Z e P p root start c) :
    letI := Cube.redLabelAction o e P
    Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓
      (stageDeckHom Z (childStageRoot Z fresh j root u) (childStageRoute Z fresh j root start u)).range : Subgroup _) →
      ReachedRed Z e P p (childStageRoot Z fresh j root u) (childStageRoute Z fresh j root start u) c := by
  let _ := Cube.redLabelAction o e P
  intro large
  have faithful := stage_deck_injective Z (separated_overlap_faithful Z e P p geo sy ir) D t root start
  obtain ⟨s,z,eq⟩ := parent
  have marked := eq.symm ▸ z.property
  have transport := side_stage_transports_red Z fresh j root start u
  have side_big : Infinite (MulAction.stabilizer (Deck (X := X) (o := o)) c ⊓
    (basedInclusion (side Z a j) root u).range.map (stageDeckHom Z root start) : Subgroup _) :=
    transport.1 ▸ large
  have data : ∃ w : Slice (side Z a j) root,
      inPart (side Z a j) root u = inPart (side Z a j) root w ∧ peripheralSide Z c.label w.val.face ∧
        ∃ red : RedElevation e P Z p c, ambientSiteFromStage Z root start w.val = red.val := by
    rcases Cell.two j with rfl|rfl
    · rw [←left_stabilizer_range root (side Z a 0) (side Z a 1) u] at side_big
      obtain ⟨w,adj,red,model,read⟩ := side_with_infinite_intersection_contains_red Z e P p root start
        geo sy ir fresh faithful c s marked (.left (inPart (side Z a 0) root u)) (fun _ ne => by cases ne) side_big
      exact ⟨⟨w.val,w.property.1⟩,left_component_of_incidence root _ _ u w adj,red,model,read⟩
    · rw [←right_stabilizer_range root (side Z a 0) (side Z a 1) u] at side_big
      obtain ⟨w,adj,red,model,read⟩ := side_with_infinite_intersection_contains_red Z e P p root start
        geo sy ir fresh faithful c s marked (.right (inPart (side Z a 1) root u)) (fun _ ne => by cases ne) side_big
      exact ⟨⟨w.val,w.property.2⟩,right_component_of_incidence root _ _ u w adj,red,model,read⟩
  obtain ⟨w,connected,red,model,read⟩ := data
  obtain ⟨y,hits⟩ := transport.2 c.label w connected red
  exact ⟨y,model,hits.trans read⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_red_gives_fullness
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.first_stage_reaches_red
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.child_stage_reaches_red
