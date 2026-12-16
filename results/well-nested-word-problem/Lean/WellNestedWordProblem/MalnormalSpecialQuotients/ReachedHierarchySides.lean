import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedEdgeGroups
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSideStabilizerTransport

/-! The initial subgroup is the full parity deck group. Each side
vertex in a cut represents a reached stage with one more cut. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : V)
local instance instDecidableEqHyperplane_wNMSQTReachedHierarchySides : DecidableEq (Hyperplane X) := Classical.decEq _

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

private theorem initial_stage_ambient_eq :
    stageAmbientFunctor (D := ∅) (t := 0) Z = 𝟭 (FreeGroupoid (Stage Z ∅ 0)) := by
  have same : (uncut_cell_monotone (D := ∅) (t := 0) Z).functor = 𝟭 (Stage Z ∅ 0) := by
    exact CategoryTheory.Functor.ext (fun x => Subtype.ext (uncut_cell_value Z x))
      (fun _ _ _ => Subsingleton.elim ..)
  change FreeGroupoid.map (uncut_cell_monotone Z).functor = _
  rw [same,FreeGroupoid.map_id]

def initialReachedStage : ReachedStage Z o :=
  let r := AugmentedFoot Z (X := X) (o,0)
  ⟨⟨∅,0,r⟩,⟨eqToHom (Functor.congr_obj (initial_stage_ambient_eq Z).symm r)⟩⟩

theorem initial_reached_stage_top : reachedStageImage Z o (initialReachedStage Z o) = ⊤ := by
  let r := AugmentedFoot Z (X := X) (o,0)
  let J := stageAmbientFunctor (D := ∅) (t := 0) Z
  let start : r ⟶ J.obj r := chosenRoute Z o (initialReachedStage Z o)
  have eq := initial_stage_ambient_eq Z
  have fullyfaithful : J.FullyFaithful :=
    (congrArg (fun F : FreeGroupoid (Stage Z ∅ 0) ⥤ FreeGroupoid (Stage Z ∅ 0) => F.FullyFaithful)
      eq.symm).mp (CategoryTheory.Functor.FullyFaithful.id _)
  refine top_unique ?_
  intro h _
  let k : End r := (projectedDeckEquiv (o := o) Z).symm h
  let p := fullyfaithful.preimage (Groupoid.inv start ≫ k ≫ start)
  refine ⟨p,?_⟩
  change projectedDeckEquiv Z (start ≫ J.map p ≫ Groupoid.inv start) = h
  have read := fullyfaithful.map_preimage (Groupoid.inv start ≫ k ≫ start)
  have same : start ≫ J.map p ≫ Groupoid.inv start = k := by
    refine (congrArg (fun q : End (J.obj r) => start ≫ q ≫ Groupoid.inv start) read).trans ?_
    calc
      _ = ((start ≫ Groupoid.inv start) ≫ k) ≫ (start ≫ Groupoid.inv start) := by simp only [Category.assoc]
      _ = k := by rw [Groupoid.comp_inv,Category.id_comp,Category.comp_id]
  exact (congrArg (projectedDeckEquiv Z) same).trans ((projectedDeckEquiv Z).apply_symm_apply _)

variable (j : ReachedCut Z o)
private abbrev root := j.stage.val.root
private abbrev lower := side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 0
private abbrev upper := side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 1

theorem reached_cut_side_is_child (faithful : OverlapFaithful Z o) (v : ReachedCutVertex Z o j)
    (side_node : ∀ k : Overlap (pull (root Z o j) (lower Z o j)) (pull (root Z o j) (upper Z o j)),
      v ≠ .middle k) :
    letI := reachedCutAction Z o j faithful
    ∃ (k : ReachedStage Z o) (g : Deck (X := X) (o := o)),
      k.val.cuts = insert j.wall j.stage.val.cuts ∧
      (MulAction.stabilizer (reachedStageImage Z o j.stage) v).map (reachedStageImage Z o j.stage).subtype =
        (reachedStageImage Z o k).map (MulAut.conj g).toMonoidHom := by
  let _ := reachedCutAction Z o j faithful
  have lift (s : ZMod 2) (u : Slice (side Z j.wall s) (root Z o j))
      (eq : cutStabilizer (root Z o j) (lower Z o j) (upper Z o j) v =
        (basedInclusion (side Z j.wall s) (root Z o j) u).range) :
      ∃ (k : ReachedStage Z o) (g : Deck (X := X) (o := o)),
        k.val.cuts = insert j.wall j.stage.val.cuts ∧
        (MulAction.stabilizer (reachedStageImage Z o j.stage) v).map (reachedStageImage Z o j.stage).subtype =
          (reachedStageImage Z o k).map (MulAut.conj g).toMonoidHom := by
    obtain ⟨r,route,read⟩ := side_image_projects Z j.fresh s (root Z o j) (chosenRoute Z o j.stage) u
    let k : ReachedStage Z o := ⟨⟨insert j.wall j.stage.val.cuts,Function.update j.stage.val.sheet j.wall s,r⟩,⟨route⟩⟩
    obtain ⟨g,same⟩ := stage_images_conjugate Z o r (chosenRoute Z o k) route
    refine ⟨k,g,rfl,(reached_cut_stabilizer_image Z o j faithful v).trans ?_⟩
    exact (congrArg (fun A : Subgroup (End (root Z o j)) =>
      A.map (stageDeckHom Z (root Z o j) (chosenRoute Z o j.stage))) eq).trans (read.symm.trans same)
  rcases v with ⟨c⟩|⟨c⟩|⟨k⟩
  · induction c using Quot.ind with
    | _ u => exact lift 0 u (left_stabilizer_range _ _ _ u)
  · induction c using Quot.ind with
    | _ u => exact lift 1 u (right_stabilizer_range _ _ _ u)
  · exact (side_node k rfl).elim

theorem reached_cut_edge_is_represented (faithful : OverlapFaithful Z o)
    (u v : ReachedCutVertex Z o j) (edge : (reachedCutGraph Z o j).Adj u v) :
    letI := reachedCutAction Z o j faithful
    ∃ (k : ReachedMiddle Z o) (g : Deck (X := X) (o := o)), k.cut = j ∧
      (MulAction.stabilizer (reachedStageImage Z o j.stage) u ⊓
        MulAction.stabilizer (reachedStageImage Z o j.stage) v).map (reachedStageImage Z o j.stage).subtype =
        (reachedMiddleImage Z o k).map (MulAut.conj g).toMonoidHom := by
  let _ := reachedCutAction Z o j faithful
  let f := (reachedStageImage Z o j.stage).subtype
  rw [Subgroup.map_inf _ _ f (reachedStageImage Z o j.stage).subtype_injective,
    reached_cut_stabilizer_image Z o j faithful u,reached_cut_stabilizer_image Z o j faithful v,
    ←Subgroup.map_inf _ _ _ (stage_deck_injective Z faithful j.stage.val.cuts j.stage.val.sheet
      j.stage.val.root (chosenRoute Z o j.stage))]
  exact actual_edge_image_represented Z o j u v edge

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.initial_reached_stage_top
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_cut_side_is_child
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_cut_edge_is_represented
