import WellNestedWordProblem.CubicalGeometry.MedianGrading

/-! An ordered edge of the wall dual has a single discarded
halfspace. Reversing the edge complements it, and parallel edges
of a square discard the same halfspace. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}

def discardedHalfspace {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) : Set A :=
  e.choose

theorem discarded_difference {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) :
    x.chosen\y.chosen={discardedHalfspace e} := e.choose_spec.1

theorem discarded_reverse_difference {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) :
    y.chosen\x.chosen={(discardedHalfspace e)ᶜ} := e.choose_spec.2

theorem discarded_mem_of_edge {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) :
    discardedHalfspace e∈x.chosen ∧ discardedHalfspace e∉y.chosen := by
  change discardedHalfspace e∈x.chosen\y.chosen
  rw [discarded_difference e]
  exact Set.mem_singleton _

theorem discarded_of_difference {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) {U : Set A}
    (hx : U∈x.chosen) (hy : U∉y.chosen) : discardedHalfspace e=U :=
  (Set.mem_singleton_iff.mp (discarded_difference e ▸ (show U∈x.chosen\y.chosen from ⟨hx,hy⟩))).symm

theorem discarded_of_reverse {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) :
    discardedHalfspace e.symm=(discardedHalfspace e)ᶜ := by
  have same : ({discardedHalfspace e.symm} : Set (Set A))={(discardedHalfspace e)ᶜ} :=
    (discarded_difference e.symm).symm.trans (discarded_reverse_difference e)
  exact Set.singleton_injective same

private theorem target_eq_of_discarded {x y z : Orientation seeds}
    (xy : (dualGraph seeds).Adj x y) (xz : (dualGraph seeds).Adj x z)
    (same : discardedHalfspace xy=discardedHalfspace xz) : y=z := by
  have l : x.chosen\y.chosen=x.chosen\z.chosen :=
    (discarded_difference xy).trans (same ▸ (discarded_difference xz).symm)
  have r : y.chosen\x.chosen=z.chosen\x.chosen :=
    (discarded_reverse_difference xy).trans (same ▸ (discarded_reverse_difference xz).symm)
  apply Orientation.ext_chosen
  ext U
  have read₁ : U∈x.chosen\y.chosen ↔ U∈x.chosen\z.chosen := by rw [l]
  have read₂ : U∈y.chosen\x.chosen ↔ U∈z.chosen\x.chosen := by rw [r]
  change (_ ∧ _) ↔ (_ ∧ _) at read₁ read₂
  tauto

theorem parallel_square_edges_discard_same_halfspace {x y z w : Vertices seeds}
    (xy : (dualGraph seeds).Adj x.val y.val) (yw : (dualGraph seeds).Adj y.val w.val)
    (xz : (dualGraph seeds).Adj x.val z.val) (zw : (dualGraph seeds).Adj z.val w.val)
    (sides : y≠z) (diagonal : x≠w) :
    discardedHalfspace xy=discardedHalfspace zw ∧ discardedHalfspace xz=discardedHalfspace yw := by
  let B := principalGrading seeds
  have rise := B.layers xy
  have fall := B.layers yw
  have notEdge : ¬(dualGraph seeds).Adj x.val w.val := by
    intro edge
    have extra := B.layers edge
    omega
  have reach := xy.reachable.trans yw.reachable
  have long := reach.one_lt_dist_of_ne_of_not_adj (fun eq => diagonal (Subtype.ext eq)) notEdge
  have short := (dualGraph seeds).dist_le (.cons xy yw.toWalk)
  have xw : (dualGraph seeds).dist x.val w.val=2 := by
    change (dualGraph seeds).dist x.val w.val≤1+1 at short
    omega
  have path₁ : Between x.val y.val w.val := by
    refine ⟨xy.reachable,yw.reachable,?_⟩
    rw [dist_eq_one_iff_adj.mpr xy,dist_eq_one_iff_adj.mpr yw,xw]
  have path₂ : Between x.val z.val w.val := by
    refine ⟨xz.reachable,zw.reachable,?_⟩
    rw [dist_eq_one_iff_adj.mpr xz,dist_eq_one_iff_adj.mpr zw,xw]
  have distinct : discardedHalfspace xy≠discardedHalfspace xz :=
    fun h => sides (Subtype.ext (target_eq_of_discarded xy xz h))
  have turn {a v t b : Orientation seeds} (av : (dualGraph seeds).Adj a v)
      (at_ : (dualGraph seeds).Adj a t) (tb : (dualGraph seeds).Adj t b)
      (bt : Between a v b) (different : discardedHalfspace av≠discardedHalfspace at_) :
      discardedHalfspace av=discardedHalfspace tb := by
    have hv := discarded_mem_of_edge av
    have stays : discardedHalfspace av∈t.chosen := by
      by_contra absent
      exact different (discarded_of_difference at_ hv.1 absent).symm
    have lost : discardedHalfspace av∉b.chosen := fun h => hv.2 (common_of_between bt ⟨hv.1,h⟩)
    exact (discarded_of_difference tb stays lost).symm
  exact ⟨turn xy xz zw path₁ distinct,turn xz xy yw path₂ distinct.symm⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.parallel_square_edges_discard_same_halfspace
