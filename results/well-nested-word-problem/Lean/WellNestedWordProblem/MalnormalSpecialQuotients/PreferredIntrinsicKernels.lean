import WellNestedWordProblem.MalnormalSpecialQuotients.BasedCompletionDeckLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicWallLabelRetract
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRefinesDeckCover

/-! In the preferred elevation the ambient completion kernel is
the intrinsic completion kernel of the boundary local model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L→L→Prop} {X : Local E V} (P : Peripheral X)

theorem original_of_intrinsic_wall_labels :
    (labelHom X).comp (intrinsicLabelMap P)=labelHom P.Y := by
  apply Artin.hom_ext
  intro a
  change labelHom X (intrinsicLabelMap P (gen (adj P.Y) a))=labelHom P.Y (gen (adj P.Y) a)
  rw [intrinsicLabelMap,Artin.reindex_gen,labelHom_gen,labelHom_gen,color_map_wall]

theorem path_with_intrinsic_wall_labels_embeds (injective : Function.Injective (mapWall P))
    {u v : P.W} {g : Artin (adj P.Y)} (path : Path (refined P.Y) u g v) :
    Path (refined X) (P.vertex u) (intrinsicLabelMap P g) (P.vertex v) := by
  apply (relativeRefined P).map_path
  induction path with
  | nil => simpa only [map_one] using Path.nil _
  | plus a _ e ih =>
    have edge := (intrinsic_edge_iff_relative P injective a _ _).mp e
    have eq : intrinsicLabelMap P (gen (adj P.Y) a)=gen (adj X) (mapWall P a) := Artin.reindex_gen ..
    rw [map_mul,eq]
    exact ih.plus _ edge
  | minus a _ e ih =>
    have edge := (intrinsic_edge_iff_relative P injective a _ _).mp e
    have eq : intrinsicLabelMap P (gen (adj P.Y) a)=gen (adj X) (mapWall P a) := Artin.reindex_gen ..
    rw [map_mul,map_inv,eq]
    exact ih.minus _ edge

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L V Q : Type} [Finite L] [Finite V] [Group Q] {E : L→L→Prop}
variable (X : Local E V) (o : V) (J : Subgroup (Artin E)) [J.FiniteIndex]
variable {A : Set (sites X o)} (P : PreferredBasedCarrierModel X o J A)

def preferredBoundaryLoopEquiv : preferredBoundary X o J A ≃*loops P.model.Y P.base :=
  ((preferredBoundary X o J A).equivMapOfInjective (loops X o).subtype (loops X o).subtype_injective).trans
    (MulEquiv.subgroupCongr P.loops_eq.symm)

theorem preferred_boundary_refined_label_agrees (g : preferredBoundary X o J A) :
    letI : Finite P.model.W := P.finite
    let h := (refinedEquiv P.model.Y P.base).symm (preferredBoundaryLoopEquiv X o J P g)
    basedRefinedDeckLabel X o J ⟨g.val,g.property.2⟩=intrinsicLabelMap P.model h.val := by
  let _ : Finite P.model.W := P.finite
  let h := (refinedEquiv P.model.Y P.base).symm (preferredBoundaryLoopEquiv X o J P g)
  change basedRefinedDeckLabel X o J ⟨g.val,g.property.2⟩=intrinsicLabelMap P.model h.val
  have path := path_with_intrinsic_wall_labels_embeds P.model P.wall_injective h.property
  rw [P.pointed] at path
  apply based_refined_deck_label_unique X o J _ _ path
  have read := DFunLike.congr_fun (original_of_intrinsic_wall_labels P.model) h.val
  change labelHom (basedModel X J) (intrinsicLabelMap P.model h.val)=labelHom P.model.Y h.val at read
  exact read.trans (congrArg Subtype.val ((refinedEquiv P.model.Y P.base).apply_symm_apply
    (preferredBoundaryLoopEquiv X o J P g)))

theorem ambient_completion_on_preferred_boundary (π : Artin (adj P.model.Y)→*Q)
    (g : preferredBoundary X o J A) :
    letI : Finite P.model.W := P.finite
    let Z := preferredWallLabels X o J P
    let h := (refinedEquiv P.model.Y P.base).symm (preferredBoundaryLoopEquiv X o J P g)
    basedRefinedDeckLabel X o J ⟨g.val,g.property.2⟩∈
      (finiteLiftedHom Z.Y (π.comp (intrinsicLabelProjection P.model P.wall_injective))).ker ↔
      h.val∈(finiteLiftedHom (refined P.model.Y) π).ker := by
  let _ : Finite P.model.W := P.finite
  dsimp only
  rw [preferred_boundary_refined_label_agrees X o J P g]
  exact SetLike.ext_iff.mp (extend_intrinsic_completion_quotient P.model P.wall_injective π) _

end

section

variable {L V : Type} [Finite V] {E : L→L→Prop}

theorem intrinsic_completion_refines_boundary_kernel (D : Local E V) (p : V)
    (given : FiniteIndexNormalSubgroup (loops D p)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E),
      ((finiteLiftedHom D (QuotientGroup.mk' N.toSubgroup)).ker.comap (loops D p).subtype)≤given.toSubgroup := by
  obtain ⟨N,_,below⟩ := artin_cover_refines_finite_deck_cover D p given
    (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup (Artin E)))
  let q := QuotientGroup.mk' N.toSubgroup
  refine ⟨N,fun g gh => below ?_⟩
  have ready := (mem_finite_completion_kernel D q g.val).mp gh p
  have read := original_travel D g.property 1
  rw [read,one_mul] at ready
  exact (QuotientGroup.eq_one_iff g.val).mp ready.2

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.ambient_completion_on_preferred_boundary
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.intrinsic_completion_refines_boundary_kernel
