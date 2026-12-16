import WellNestedWordProblem.RelativeSurfaceMaps.ComponentEdges
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentVertexLabels
import WellNestedWordProblem.RelativeSurfaceMaps.TreeEuler
import WNGraphPairFreeProductBasis

/-! The stabilizer of a retained component is a finite-rank free
group. Its Euler characteristic is computed from that component's
actual vertex classes, using the original vertex groups. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open scoped BigOperators
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)
variable (c : B.Components)

def componentVertexBasis {X : Orbit a → Type}
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (o : Orbit (B.componentTreeAction c)) :
    Fix (B.componentTreeAction c) ((B.componentDomain c).point o) ≃* FreeGroup (X (B.componentVertexBase c o)) := by
  letI := vertexMulAction a
  let v := (B.componentDomain c).point o
  let w := B.baseVertex c v
  have base : orbitOf a w = B.componentVertexBase c o :=
    congrArg (B.componentVertexBase c) ((B.componentDomain c).class_point o)
  rw [← base]
  let conjugate : Fix a (d.point (orbitOf a w)) ≃* Fix a w :=
    MulAction.stabilizerEquivStabilizer (locates d w).symm
  exact (B.componentVertexGroup c v).trans (conjugate.symm.trans (basis _))

theorem component_cyclic_generators
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G))
    (e : Edge (B.componentTree c)) :
    ∃ z : Rim (a := B.componentTreeAction c) e,
      (∀ h : Rim (a := B.componentTreeAction c) e, ∃ n : ℤ, z ^ n = h) ∧
      ¬ IsOfFinOrder (z : B.ComponentGroup c) := by
  obtain ⟨z, span, infinite⟩ := cyclic (B.componentBaseEdge c e)
  let f := B.componentEdgeGroup c e
  refine ⟨f.symm z, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := span (f x)
    exact ⟨n, by rw [← map_zpow, hn, MulEquiv.symm_apply_apply]⟩
  · intro finite
    obtain ⟨n, hn, power⟩ := finite.exists_pow_eq_one
    apply infinite
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    have same : ((f.symm z).val : G) = z.val :=
      congrArg Subtype.val (f.apply_symm_apply z)
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, same] using
      congrArg (fun g : B.ComponentGroup c => (g : G)) power

variable [Finite (Orbit a)] [Finite (EdgeClass a)] [∀ j, Finite (M.VertexCopy j)]
variable {X : Orbit a → Type} [∀ o, Fintype (X o)]

/-- The retained graph has finitely many vertex and edge classes, so
the original finite vertex bases and its edge transports generate
the component group. -/
theorem component_fg (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o))
    (no : NoInversion a) : Group.FG (B.ComponentGroup c) := by
  let _ := B.finite_component_vertices c
  let _ := B.finite_component_edges c no
  apply fg_of_finite_quotient (B.componentDomain c)
  intro o
  let f := (B.componentVertexBasis c basis o).symm
  exact Group.fg_of_surjective (f := f.toMonoidHom) f.surjective

def componentRank (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o))
    (no : NoInversion a) : ℕ :=
  letI := B.component_fg c basis no
  Group.rank (B.ComponentGroup c)

theorem component_finite_basis [IsFreeGroup G]
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a) :
    ∃ (E : Type) (_ : Fintype E) (f : B.ComponentGroup c ≃* FreeGroup E), Nat.card E = B.componentRank c basis no := by
  let _ := B.component_fg c basis no
  let f := IsFreeGroup.toFreeGroup (B.ComponentGroup c)
  let E := IsFreeGroup.Generators (B.ComponentGroup c)
  let _ : Finite E := WellNestedWordProblem.GraphPair.Whitehead.finite_basis_of_fg f
  let _ := Fintype.ofFinite E
  refine ⟨E, inferInstance, f, ?_⟩
  change Nat.card E = Group.rank (B.ComponentGroup c)
  rw [Group.rank_congr f, MarshallHall.rank_freeGroup_finite, Nat.card_eq_fintype_card]

set_option maxHeartbeats 1350000 in
/-- Negative Euler characteristic of one connected component, using
the ranks of its retained vertex groups. Every edge group is cyclic. -/
theorem component_euler [IsFreeGroup G]
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a)
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G)) :
    letI := @Fintype.ofFinite _ (B.finite_component_vertices c)
    (B.componentRank c basis no : ℤ) - 1 =
      ∑ o : Orbit (B.componentTreeAction c), ((Nat.card (X (B.componentVertexBase c o)) : ℤ) - 1) := by
  classical
  let _ := B.finite_component_vertices c
  let _ := B.finite_component_edges c no
  let _ := Fintype.ofFinite (Orbit (B.componentTreeAction c))
  let _ := Fintype.ofFinite (EdgeClass (B.componentTreeAction c))
  obtain ⟨E, finite, f, rank⟩ := B.component_finite_basis c basis no
  let _ := finite
  choose z span infinite using fun q : EdgeClass (B.componentTreeAction c) =>
    B.component_cyclic_generators c cyclic (representative (B.componentDomain c) q)
  have count := tree_euler (B.componentDomain c) f.symm (B.component_no_inversion c no)
    (B.componentVertexBasis c basis) z span infinite
  rw [rank] at count
  have middle : Nat.card (Σ o : Orbit (B.componentTreeAction c), X (B.componentVertexBase c o)) =
      ∑ o : Orbit (B.componentTreeAction c), Nat.card (X (B.componentVertexBase c o)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [middle] at count
  have integer := congrArg (fun n : ℕ => (n : ℤ)) count
  push_cast at integer
  change (B.componentRank c basis no : ℤ) - 1 =
    ∑ o : Orbit (B.componentTreeAction c), ((Nat.card (X (B.componentVertexBase c o)) : ℤ) - 1)
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card]
  linarith

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentVertexBasis
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_cyclic_generators
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_finite_basis
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_euler
