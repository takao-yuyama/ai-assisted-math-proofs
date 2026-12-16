import WNGeometryGlobalCutSimplicial
import WNGeometryCutEdgeStabilizers
import WNGeometryCutPruning
import WNGeometryTreeEndCut
import WNBassFreeVertexAction

/-! The component associated to a fixed successor class carries the
original group action. The action has no inversions and no fixed vertex. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

section Component

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X] [CompactSpace X]
variable {R : Setoid X} {above : finiteCutSetoid X ≤ R}
variable {G : Type*} [Group G] (β : G →* X ≃ₜ X)
variable (invariant : ∀ g x y, R.r x y → R.r (β g x) (β g y))
variable (full : (pretree (X := X)).Full (lifted R above))
local notation "M" => (pretree (X := X))
local notation "L" => lifted R above
local notation "Q" => MedianPretree.quotient M L full
local notation "σ" => quotientMove (above := above) β invariant

abbrev CutComponent (o : Quotient L) := {v : Quotient L // ((Q).interval o v).Finite}

noncomputable def componentGraph (o : Quotient L) : SimpleGraph (CutComponent full o) :=
  (Q).graph.induce {v | ((Q).interval o v).Finite}

theorem component_isTree (o : Quotient L) : (componentGraph full o).IsTree :=
  (Q).finite_interval_class_isTree o

@[instance_reducible] noncomputable def componentAction
    (α : G →* X ≃ₜ X) (compatible : ∀ g x y, R.r x y → R.r (α g x) (α g y))
    (base : Quotient L) (closed : ∀ g, ((Q).interval base (quotientMove α compatible g base)).Finite) :
    MulAction G (CutComponent full base) :=
  { smul := fun g v =>
      ⟨quotientMove α compatible g v.val, ((Q).finiteInterval).trans (closed g) (by
        change ((Q).interval (quotientMove α compatible g base) (quotientMove α compatible g v.val)).Finite
        rw [← quotientAction_interval α compatible full]
        exact v.property.image _)⟩
    one_smul := fun v => Subtype.ext (quotientMove_one α compatible v.val)
    mul_smul := fun g h v => Subtype.ext (quotientMove_mul α compatible g h v.val) }

variable (o : Quotient (lifted R above))
variable (fixed : ∀ (g : G),
  (((pretree (X := X)).quotient (lifted R above) full).interval o
    (quotientMove (above := above) β invariant g o)).Finite)

theorem component_adj (g : G) {u v : CutComponent full o} (adj : (componentGraph full o).Adj u v) :
    (componentGraph full o).Adj ((componentAction full β invariant o fixed).smul g u)
      ((componentAction full β invariant o fixed).smul g v) :=
  quotientAction_adj β invariant full g adj

theorem component_no_inversion (g : G) {u v : CutComponent full o}
    (adj : (componentGraph full o).Adj u v) (hu : (componentAction full β invariant o fixed).smul g u = v)
    (hv : (componentAction full β invariant o fixed).smul g v = u) : False :=
  quotientAction_no_inversion β invariant full g adj (congrArg Subtype.val hu) (congrArg Subtype.val hv)

theorem component_no_fixed (moves : ∀ x, ∃ g, ¬ R.r x (β g x))
    (v : CutComponent full o) : ∃ g, (componentAction full β invariant o fixed).smul g v ≠ v := by
  obtain ⟨u, eq⟩ := (bijective_quotientBoundary R above).surjective v.val
  obtain ⟨x, rfl⟩ := Quotient.exists_rep u
  change Quotient.mk L (boundaryPoint x) = v.val at eq
  obtain ⟨g, no⟩ := moves x
  refine ⟨g, fun contrary => no ((lifted_on_boundary R above x (β g x)).mp (Quotient.exact ?_))⟩
  have base : σ g v.val = v.val := congrArg Subtype.val contrary
  rw [← eq, quotientAction_boundary β invariant] at base
  exact base.symm

#print axioms component_isTree
#print axioms component_adj
#print axioms component_no_inversion
#print axioms component_no_fixed

end Component

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] [Infinite G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)

local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

theorem global_cut_tree_action_alternative (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ) :
    letI := connected_boundary m C hyp ends
    Nontrivial (RationalQuot Y) ∨
      ∃ (V : Type) (D : SimpleGraph V) (A : MulAction G V),
        D.IsTree ∧ let move := A.toSMul.smul
        (∀ g u v, D.Adj u v → D.Adj (move g u) (move g v)) ∧
        (∀ g u v, D.Adj u v → move g u = v → move g v = u → False) ∧
        (∀ v, ∃ g, move g v ≠ v) ∧
        (∀ g u v, D.Adj u v → g ≠ 1 → move g u = u → move g v = v →
          (∀ w, D.Adj u w → w = v) ∨ (∀ w, D.Adj v w → w = u)) := by
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let _ : CompactSpace Y := compact_boundary m C hyp
  rcases global_cut_simplicial_alternative m C hyp ends wp tf p cut with nontrivial | tree
  · exact Or.inl nontrivial
  obtain ⟨R, above, full, _, equiv, fresh, x, fixed, _⟩ := tree
  let S := finiteCutSuccessor R
  have all (g : G) : S.r x (β g x) := by
    obtain ⟨w, rfl⟩ := m.generates g
    induction w with
    | nil =>
      change S.r x (β 1 x)
      simpa only [map_one, Homeomorph.one_apply] using S.refl x
    | cons a w ih =>
      change S.r x (β (ev a * MullerSchupp.GrammarDifferences.read ev w) x)
      rw [map_mul, Homeomorph.mul_apply]
      exact S.trans (fixed a) (finiteCutSuccessor_equivariant R (β (ev a)) (equiv (ev a) _ _) ih)
  let M := pretree (X := Y)
  let L := lifted R above
  let Q := M.quotient L full
  let o := Quotient.mk L (boundaryPoint x)
  have stable (g : G) : ((Q).interval o (quotientMove β equiv g o)).Finite := by
    change ((Q).interval (Quotient.mk L (boundaryPoint x))
      (quotientMove β equiv g (Quotient.mk L (boundaryPoint x)))).Finite
    rw [quotientAction_boundary β equiv]
    exact (derived_on_boundary_iff R above full x (β g x)).mpr (all g)
  refine Or.inr ⟨CutComponent full o, componentGraph full o, componentAction full β equiv o stable,
    component_isTree full o, fun g _ _ e => component_adj β equiv full o stable g e,
    fun g _ _ e a b => component_no_inversion β equiv full o stable g e a b,
    component_no_fixed β equiv full o stable (fun y => by
      obtain ⟨t, h⟩ := fresh y
      exact ⟨ev t, h⟩), ?_⟩
  intro g u v edge non hu hv
  rcases stabilized_edge_has_terminal_endpoint m C hyp equiv full wp tf non
      (show Q.graph.Adj u.val v.val from edge) (congrArg Subtype.val hu) (congrArg Subtype.val hv) with l | r
  · exact Or.inl (fun w adjacent => Subtype.ext (l w.val adjacent))
  · exact Or.inr (fun w adjacent => Subtype.ext (r w.val adjacent))

/-- In the torsion-free, freely indecomposable, noncyclic case
the fixed successor class is impossible. -/
theorem rational_quotient_nontrivial_of_indecomposable (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ)
    (ind : WellNestedWordProblem.ResidualFreeFactors.Indecomposable G) (noncyclic : ¬ Nonempty (Multiplicative ℤ ≃* G)) :
    letI := connected_boundary m C hyp ends
    Nontrivial (RationalQuot Y) := by
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  rcases global_cut_tree_action_alternative m C hyp ends wp tf p cut with proper | ⟨V, D, action, tree, pres, no, moves, terminal⟩
  · exact proper
  obtain ⟨base⟩ := tree.connected.nonempty
  rcases WNPlane.TreeAction.splitting_of_graph_action_after_pruning tree base action pres no moves terminal
      with ⟨d, tooMany⟩ | cyclic
  · exact (Nat.not_lt_of_ge (ind d) tooMany).elim
  · exact (noncyclic cyclic).elim

/-- The preceding alternative gives a nontrivial rational quotient
for the one-ended torsion-free counterexamples in the classification. -/
theorem rational_quotient_nontrivial_of_not_virtually_free (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ)
    (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H) :
    letI := connected_boundary m C hyp ends
    Nontrivial (RationalQuot Y) := by
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  rcases global_cut_tree_action_alternative m C hyp ends wp tf p cut with proper | ⟨V, D, action, tree, pres, no, moves, terminal⟩
  · exact proper
  obtain ⟨base⟩ := tree.connected.nonempty
  obtain ⟨_, _, pruned, inv, ed, changes⟩ := WNPlane.TreeAction.pruned_of_graph_action tree base action pres no moves terminal
  have free : IsFreeGroup G := WellNestedWordProblem.BassSerre.free_of_trivial_vertex_stabilizers inv ed
    (fun g v fixed => WNPlane.TreeAction.one_ended_edge_free_vertex_free pruned m ends tf ed changes v g fixed)
  let _ := free
  exact (bad ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv (Subgroup.topEquiv).symm⟩).elim

#print axioms global_cut_tree_action_alternative
#print axioms rational_quotient_nontrivial_of_not_virtually_free
#print axioms rational_quotient_nontrivial_of_indecomposable

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
