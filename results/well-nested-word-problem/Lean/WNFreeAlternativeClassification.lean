import WNGroupClassification
import WNPlaneFreeAlternative
import WNExchangeTorsionFinite

/-! Unconditional Tits alternative for finitely generated subgroups of
a group with a well-nested word problem. In particular the classification
holds for every finitely generated group without a rank-two free subgroup. -/
namespace WellNestedWordProblem.Classification
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WNPlane
attribute [local instance] WNPlane.projectInstance
variable {G H T : Type} [Group G] [Group H]

theorem subgroup_alternative {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (S : Subgroup G) (fg : S.FG) :
    Group.IsVirtuallyCyclic S ∨ ∃g : FreeGroup Bool→*S, Function.Injective g := by
  let _ : Group.FG S := (Group.fg_iff_subgroup_fg S).mpr fg
  have h := MapDirections.image_alternative WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite m wp S.subtype
  rwa [S.range_subtype] at h

theorem alternative [Group.FG G] (wp : HasWellNestedWordProblem G) :
    Group.IsVirtuallyCyclic G ∨ ∃g : FreeGroup Bool→*G,Function.Injective g := by
  obtain ⟨T,ev,⟨m⟩,w⟩ := wp
  have h := MapDirections.image_alternative WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite m w (MonoidHom.id G)
  rw [(MonoidHom.id G).range_eq_top_of_surjective (fun x => ⟨x,rfl⟩)] at h
  let e := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)
  rcases h with small|⟨g,inj⟩
  · let _ := small
    exact Or.inl (Group.IsVirtuallyCyclic.of_surjective e.toMonoidHom e.surjective)
  · exact Or.inr ⟨e.toMonoidHom.comp g,e.injective.comp inj⟩

theorem without_free_subgroup [Group.FG G] (no : ¬∃g : FreeGroup Bool→*G,Function.Injective g) :
    (HasWellNestedWordProblem G ↔ ∃S : Subgroup G,S.FiniteIndex ∧ IsFreeGroup S) ∧
    (HasWellNestedWordProblem G ↔ Group.IsVirtuallyCyclic G) := by
  obtain ⟨_,_,⟨m⟩⟩ := fg_marking G
  have vc (wp : HasWellNestedWordProblem G) : Group.IsVirtuallyCyclic G := (alternative wp).resolve_right no
  refine ⟨⟨fun wp => (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp ((virtually_nilpotent_iff (vc wp).isVirtuallyNilpotent m).mp
    ((hasWellNestedWordProblem_iff_isWellNestedMCFL m).mp wp)),hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩,⟨vc,?_⟩⟩
  exact fun cyc => (hasWellNestedWordProblem_iff_isWellNestedMCFL m).mpr ((virtually_nilpotent_iff_vc cyc.isVirtuallyNilpotent m).mpr cyc)

theorem torsion [Group.FG G] (tor : IsMulTorsion G) (wp : HasWellNestedWordProblem G) : Finite G := by
  obtain ⟨T,ev,⟨m⟩,w⟩ := wp
  exact WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite G T ev m w tor

#print axioms subgroup_alternative
#print axioms alternative
#print axioms without_free_subgroup
#print axioms torsion
end WellNestedWordProblem.Classification
