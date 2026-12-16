import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicCompletionKernel
import WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

/-! A wall-injective peripheral includes the Artin group of its
intrinsic wall labels as the subgroup on an induced subgraph.
Its return-label quotient extends to the ambient labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin
noncomputable section
variable {L V Q : Type} [Group Q]
variable {E : L→L→Prop} {X : Local E V}
variable (P : Peripheral X) (injective : Function.Injective (mapWall P))

private abbrev Used := Set.range (mapWall P)
private abbrev wallIndex : Hyperplane P.Y ≃ Used P := Equiv.ofInjective (mapWall P) injective

private theorem back_commutes (a b : Used P)
    (h : LabelRestriction.graph (adj X) (· ∈ Used P) a b) :
    adj P.Y ((wallIndex P injective).symm a) ((wallIndex P injective).symm b) := by
  have ea : mapWall P ((wallIndex P injective).symm a)=a.val :=
    congrArg Subtype.val ((wallIndex P injective).apply_symm_apply a)
  have eb : mapWall P ((wallIndex P injective).symm b)=b.val :=
    congrArg Subtype.val ((wallIndex P injective).apply_symm_apply b)
  change E (color X a.val) (color X b.val) at h
  change E (color P.Y _) (color P.Y _)
  rwa [←color_map_wall P,←color_map_wall P,ea,eb]

def intrinsicLabelProjection : Artin (adj X)→*Artin (adj P.Y) :=
  (reindex (wallIndex P injective).symm (back_commutes P injective)).comp
    (LabelRestriction.projection (adj X) (· ∈ Used P))

/-- The intrinsic wall relabelling is a retract on the level of
the corresponding right-angled Artin groups. -/
theorem intrinsic_label_projection_left_inverse :
    (intrinsicLabelProjection P injective).comp (intrinsicLabelMap P) = MonoidHom.id _ := by
  apply hom_ext
  intro a
  let k := wallIndex P injective
  let b := k a
  have same : intrinsicLabelMap P (gen _ a)=LabelRestriction.inclusion (adj X) (· ∈ Used P) (gen _ b) := by
    rw [intrinsicLabelMap,reindex_gen,LabelRestriction.inclusion_gen]
    rfl
  rw [MonoidHom.comp_apply,same,intrinsicLabelProjection,MonoidHom.comp_apply,
    LabelRestriction.projection_inclusion,reindex_gen,MonoidHom.id_apply]
  exact congrArg (gen (adj P.Y)) (k.symm_apply_apply a)

/-- A common intrinsic return quotient can be used independently
in each surrounding local model. Its canonical-completion kernel
restricts exactly as prescribed by the intrinsic boundary model. -/
theorem extend_intrinsic_completion_quotient [Finite P.W] (π : Artin (adj P.Y)→*Q) :
    ((finiteLiftedHom (relativeRefined P).Y (π.comp (intrinsicLabelProjection P injective))).ker.comap
      (intrinsicLabelMap P))=(finiteLiftedHom (refined P.Y) π).ker := by
  rw [relative_completion_kernel P injective,MonoidHom.comp_assoc,
    intrinsic_label_projection_left_inverse P injective,MonoidHom.comp_id]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.intrinsic_label_projection_left_inverse
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.extend_intrinsic_completion_quotient
