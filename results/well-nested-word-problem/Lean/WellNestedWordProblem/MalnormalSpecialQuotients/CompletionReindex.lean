import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionEquiv
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSubgraphs
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalLift

/-! Canonical completions and their return paths commute with
isomorphisms of the vertex sets and compatible reindexing of labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {L T V U : Type} [Finite V] [Finite U]
variable {E : L→L→Prop} {F : T→T→Prop} (X : Local E V) (Y : Local F U)
variable (g : L→T) (comm : ∀ a b,E a b→F (g a) (g b)) (f : V≃U)

def reindexedTrack (p : V×Artin E) : U×Artin F := (f p.1,reindex g comm p.2)

variable (edges : ∀ a x y, X.edge a x y ↔ Y.edge (g a) (f x) (f y))
include edges

theorem completed_travel_reindex (w : Artin E) (p : V×Artin E) :
    reindexedTrack g comm f (travel X w p) = travel Y (reindex g comm w) (reindexedTrack g comm f p) := by
  let Fwd := reindex g comm
  let mp := reindexedTrack g comm f
  have rot (a : L) (x : V) :
      f (rotation (X.injective_edges a) x)=rotation (Y.injective_edges (g a)) (f x) :=
    rotation_map_equiv f (edges a) _ _ x
  have rev (a : L) (x : V) :
      f ((rotation (X.injective_edges a)).symm x)=(rotation (Y.injective_edges (g a))).symm (f x) := by
    apply (rotation (Y.injective_edges (g a))).injective
    rw [Equiv.apply_symm_apply,←rot,Equiv.apply_symm_apply]
  have wgt (a : L) (x : V) : Fwd (stepWeight X a x)=stepWeight Y (g a) (f x) := by
    change Fwd (gen E a^displacement (X.injective_edges a) x) =
      gen F (g a)^displacement (Y.injective_edges (g a)) (f x)
    rw [map_zpow,reindex_gen,displacement_map_equiv f (edges a)]
  have plus (a : L) (p : V×Artin E) :
      mp (travel X (gen E a) p) = travel Y (Fwd (gen E a)) (mp p) := by
    rw [show Fwd (gen E a)=gen F (g a) from reindex_gen g comm a,travel_gen,travel_gen]
    apply Prod.ext
    · exact rot a p.1
    · change Fwd (p.2*stepWeight X a p.1)=Fwd p.2*stepWeight Y (g a) (f p.1)
      rw [map_mul,wgt]
  have minus (a : L) (p : V×Artin E) :
      mp (travel X (gen E a)⁻¹ p) = travel Y (Fwd (gen E a)⁻¹) (mp p) := by
    rw [map_inv,show Fwd (gen E a)=gen F (g a) from reindex_gen g comm a,travel_inv_gen,travel_inv_gen]
    apply Prod.ext
    · exact rev a p.1
    · change Fwd (p.2*(stepWeight X a ((rotation (X.injective_edges a)).symm p.1))⁻¹) =
        Fwd p.2*(stepWeight Y (g a) ((rotation (Y.injective_edges (g a))).symm (f p.1)))⁻¹
      rw [map_mul,map_inv,wgt,rev]
  have mem : w∈Subgroup.closure (Set.range (gen E)) := by
    rw [show Subgroup.closure (Set.range (gen E))=⊤ from PresentedGroup.closure_range_of _]
    trivial
  change mp (travel X w p)=travel Y (Fwd w) (mp p)
  induction mem using Subgroup.closure_induction_right generalizing p with
  | one => simp only [travel_one,map_one]
  | mul_right _ _ _ h ih =>
    obtain ⟨a,rfl⟩ := h
    rw [travel_mul,map_mul,travel_mul,←ih,plus]
  | mul_inv_cancel _ _ _ h ih =>
    obtain ⟨a,rfl⟩ := h
    rw [travel_mul,map_mul,travel_mul,←ih,minus]

/-- Closing at a vertex and returning in a specified subgroup are
unchanged by transporting the local model and taking a subgroup pullback. -/
theorem completed_return_condition_reindex (v : V) (w : Artin E) (N : Subgroup (Artin F)) :
    ((travel X w (v,1)).1=v ∧ (travel X w (v,1)).2∈N.comap (reindex g comm)) ↔
      ((travel Y (reindex g comm w) (f v,1)).1=f v ∧
        (travel Y (reindex g comm w) (f v,1)).2∈N) := by
  have eq := completed_travel_reindex X Y g comm f edges w (v,1)
  change reindexedTrack g comm f (travel X w (v,1)) =
    travel Y (reindex g comm w) (f v,reindex g comm 1) at eq
  rw [map_one] at eq
  rw [←eq]
  exact and_congr f.injective.eq_iff.symm Iff.rfl

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.completed_travel_reindex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.completed_return_condition_reindex
