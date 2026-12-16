import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCompletionKernel
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralRelativeLabels

/-! The finite-index kernel of canonical completion with a
specified return-label quotient is intrinsic to the coloured local
model. It is preserved by a wall-injective relabelling. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {L T V U Q : Type} [Finite V] [Finite U] [Group Q]
variable {E : L→L→Prop} {F : T→T→Prop} (X : Local E V) (Y : Local F U)
variable (g : L→T) (comm : ∀ a b,E a b→F (g a) (g b)) (f : V≃U)
variable (edges : ∀ a x y, X.edge a x y ↔ Y.edge (g a) (f x) (f y))

include edges

/-- Given matching finite quotients of the return labels, the two
completion kernels agree after pulling back along the label map. -/
theorem finite_completion_kernel_reindex (π : Artin F→*Q) :
    ((finiteLiftedHom Y π).ker.comap (reindex g comm)) =
      (finiteLiftedHom X (π.comp (reindex g comm))).ker := by
  ext w
  change reindex g comm w∈(finiteLiftedHom Y π).ker ↔
    w∈(finiteLiftedHom X (π.comp (reindex g comm))).ker
  rw [mem_finite_completion_kernel,mem_finite_completion_kernel]
  have tests (x : V) :
      ((travel Y (reindex g comm w) (f x,1)).1=f x ∧ π (travel Y (reindex g comm w) (f x,1)).2=1) ↔
      ((travel X w (x,1)).1=x ∧ (π.comp (reindex g comm)) (travel X w (x,1)).2=1) := by
    have read := completed_travel_reindex X Y g comm f edges w (x,1)
    change (f (travel X w (x,1)).1,reindex g comm (travel X w (x,1)).2) =
      travel Y (reindex g comm w) (f x,reindex g comm 1) at read
    rw [map_one] at read
    rw [←read]
    exact and_congr f.injective.eq_iff Iff.rfl
  constructor
  · exact fun all x => (tests x).mp (all (f x))
  · intro all y
    obtain ⟨v,rfl⟩ := f.surjective y
    exact (tests v).mpr (all v)

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {L V Q : Type} [Group Q]
variable {E : L→L→Prop} {X : Local E V}

def intrinsicLabelMap (P : Peripheral X) : Artin (adj P.Y)→*Artin (adj X) :=
  reindex (mapWall P) (by
    intro a b c
    change E (color X (mapWall P a)) (color X (mapWall P b))
    rwa [color_map_wall,color_map_wall])

instance relativeRefinedFinite (P : Peripheral X) [Finite P.W] : Finite (relativeRefined P).W :=
  inferInstanceAs (Finite P.W)

/-- For a wall-injective immersion, the completion based on the
ambient wall labels induces the intrinsic completion kernel. -/
theorem relative_completion_kernel (P : Peripheral X) [Finite P.W]
    (injective : Function.Injective (mapWall P)) (π : Artin (adj X)→*Q) :
    ((finiteLiftedHom (relativeRefined P).Y π).ker.comap (intrinsicLabelMap P)) =
      (finiteLiftedHom (refined P.Y) (π.comp (intrinsicLabelMap P))).ker := by
  unfold intrinsicLabelMap
  apply finite_completion_kernel_reindex (refined P.Y) (relativeRefined P).Y _ _ (Equiv.refl _)
  intro h x y
  exact intrinsic_edge_iff_relative P injective h x y

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.relative_completion_kernel
