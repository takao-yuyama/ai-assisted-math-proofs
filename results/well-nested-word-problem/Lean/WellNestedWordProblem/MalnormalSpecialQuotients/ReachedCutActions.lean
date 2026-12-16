import WellNestedWordProblem.MalnormalSpecialQuotients.EllipticSplitting
import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedStageIndices
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotUniformFaithfulness

/-! Transfer each actual cut action to the corresponding subgroup
of the ambient deck group, retaining its stabilizers and finite orbits. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : V)

structure ReachedCut where
  stage : ReachedStage Z o
  wall : Hyperplane X
  fresh : wall ∉ stage.val.cuts

instance reached_cut_finite [Finite L] [Finite V] [Finite I] [∀ i, Finite (Z i).W] :
    Finite (ReachedCut Z o) := by
  let projection (j : ReachedCut Z o) : ReachedStage Z o × Hyperplane X := (j.stage,j.wall)
  exact Finite.of_injective projection (fun ⟨_,_,_⟩ ⟨_,_,_⟩ eq => by cases eq; rfl)

variable (j : ReachedCut Z o)

private abbrev vertex := j.stage.val.root
private abbrev lower := side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 0
private abbrev upper := side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 1

abbrev ReachedCutVertex := CutNode (vertex Z o j) (lower Z o j) (upper Z o j)

def reachedCutGraph : SimpleGraph (ReachedCutVertex Z o j) :=
  Cut (vertex Z o j) (lower Z o j) (upper Z o j)

def cutImageEquiv (faithful : OverlapFaithful Z o) :
    End (vertex Z o j) ≃* reachedStageImage Z o j.stage :=
  MonoidHom.ofInjective (f := stageDeckHom Z j.stage.val.root (chosenRoute Z o j.stage))
    (stage_deck_injective Z faithful j.stage.val.cuts j.stage.val.sheet j.stage.val.root (chosenRoute Z o j.stage))

@[instance_reducible] def reachedCutAction (faithful : OverlapFaithful Z o) :
    MulAction (reachedStageImage Z o j.stage) (ReachedCutVertex Z o j) :=
  letI := deckAction (vertex Z o j) (lower Z o j) (upper Z o j)
  MulAction.compHom _ (cutImageEquiv Z o j faithful).symm.toMonoidHom

theorem reached_cut_is_tree : (reachedCutGraph Z o j).IsTree :=
  cutting_tree Z j.stage.val.root j.wall

theorem reached_cut_preserves (faithful : OverlapFaithful Z o) :
    letI := reachedCutAction Z o j faithful
    ∀ g : reachedStageImage Z o j.stage, ∀ {u v}, (reachedCutGraph Z o j).Adj u v →
      (reachedCutGraph Z o j).Adj (g • u) (g • v) := by
  let _ := reachedCutAction Z o j faithful
  intro g u v edge
  exact preserves _ _ _ ((cutImageEquiv Z o j faithful).symm g) edge

theorem reached_cut_safe (faithful : OverlapFaithful Z o) :
    letI := reachedCutAction Z o j faithful
    TreeFilling.WithoutInversions (reachedStageImage Z o j.stage) (reachedCutGraph Z o j) := by
  let _ := reachedCutAction Z o j faithful
  intro g u v edge changed _
  exact no_flip _ _ _ ((cutImageEquiv Z o j faithful).symm g) edge changed

theorem reached_cut_cocompact [Finite L] [Finite V] [Finite I] [∀ i, Finite (Z i).W]
    (faithful : OverlapFaithful Z o) :
    letI := reachedCutAction Z o j faithful
    ∃ (V₀ : Finset (ReachedCutVertex Z o j)) (E₀ : Finset (ReachedCutVertex Z o j × ReachedCutVertex Z o j)),
      (∀ v, ∃ g : reachedStageImage Z o j.stage, g • v ∈ V₀) ∧
      ∀ u v, (reachedCutGraph Z o j).Adj u v →
        ∃ g : reachedStageImage Z o j.stage, (g • u,g • v) ∈ E₀ := by
  let _ := reachedCutAction Z o j faithful
  let e := cutImageEquiv Z o j faithful
  obtain ⟨V₀,verts⟩ := node_orbits (vertex Z o j) (lower Z o j) (upper Z o j)
  obtain ⟨E₀,edges⟩ := cut_edge_orbits (vertex Z o j) (lower Z o j) (upper Z o j)
  refine ⟨V₀,E₀,?_,?_⟩
  · intro v
    obtain ⟨g,in_⟩ := verts v
    refine ⟨e g,?_⟩
    change move _ _ _ (e.symm (e g)) v ∈ V₀
    rwa [e.symm_apply_apply]
  · intro u v edge
    obtain ⟨g,in_⟩ := edges u v edge
    refine ⟨e g,?_⟩
    change (move _ _ _ (e.symm (e g)) u,move _ _ _ (e.symm (e g)) v) ∈ E₀
    rwa [e.symm_apply_apply]

theorem reached_cut_stabilizer_image (faithful : OverlapFaithful Z o) (v : ReachedCutVertex Z o j) :
    letI := reachedCutAction Z o j faithful
    (MulAction.stabilizer (reachedStageImage Z o j.stage) v).map (reachedStageImage Z o j.stage).subtype =
      (cutStabilizer (vertex Z o j) (lower Z o j) (upper Z o j) v).map
        (stageDeckHom Z j.stage.val.root (chosenRoute Z o j.stage)) := by
  let _ := reachedCutAction Z o j faithful
  let e := cutImageEquiv Z o j faithful
  have coordinate (g : End (vertex Z o j)) :
      (e g).val = stageDeckHom Z j.stage.val.root (chosenRoute Z o j.stage) g := rfl
  ext h
  constructor
  · rintro ⟨g,fix,loc⟩
    have fixes : e.symm g ∈ cutStabilizer (vertex Z o j) (lower Z o j) (upper Z o j) v := fix
    exact ⟨e.symm g,fixes,(coordinate _).symm.trans
      ((congrArg Subtype.val (e.apply_symm_apply g)).trans loc)⟩
  · rintro ⟨g,fix,loc⟩
    have fixes : e g ∈ MulAction.stabilizer (reachedStageImage Z o j.stage) v := by
      change move _ _ _ (e.symm (e g)) v = v
      rw [e.symm_apply_apply]
      exact fix
    exact ⟨e g,fixes,(coordinate _).trans loc⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_cut_cocompact
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_cut_stabilizer_image
