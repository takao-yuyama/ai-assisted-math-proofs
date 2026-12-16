import WellNestedWordProblem.RelativeSurfaceMaps.RelativeFreeAction
import WellNestedWordProblem.RelativeSurfaceMaps.AlgebraicFreeSplitting

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {G V J B : Type} [Group G] [DecidableEq B] {t : Rooted V} {a : Action G V t}
variable (d : Domain a) (basis : G ≃* FreeGroup B) (z : J → G)
local notation "Marks" => Set.range (fun j => Subgroup.zpowers (z j))

/-- Relative free indecomposability rules out a nontrivial local free
splitting whenever the incident edge groups and the assigned global
marks are elliptic in that local splitting. -/
theorem no_local_free_split (nonabelian : ¬ IsMulCommutative G)
    (indecomp : ¬ HasFreeSplitting (fun j => (basis (z j)).toWord))
    (v : V) {U : Type} {r : Rooted U}
    (c : Action (Fix a (d.point (orbitOf a v))) U r)
    (baseNo : NoInversion a) (localNo : NoInversion c)
    (free : ∀ e : Edge r, Subsingleton (Rim (a := c) e))
    (ports : ∀ e : Edge t, ∀ h : orbitOf a e.src = orbitOf a v,
      ∃ u, ∀ g : Rim (a := a) e,
        c.act (cast (congrArg (fun q : Orbit a => (Fix a (d.point q) : Type)) h) (leftRim d e g)) u = u)
    (marked : ∀ H ∈ Marks, ∃ (x : V) (hx : H ≤ Fix a x), ∀ h : orbitOf a x = orbitOf a v,
      ∃ u, ∀ g : H, c.act (cast (congrArg (fun q : Orbit a => (Fix a (d.point q) : Type)) h)
        (toHome d x (Subgroup.inclusion hx g))) u = u) :
    ∃ u, ∀ g : Fix a (d.point (orbitOf a v)), c.act g u = u := by
  by_contra split
  obtain ⟨Y,p,A,no,edges,lost,carry⟩ :=
    one_vertex_free_split (d := d) v c baseNo localNo free split ports Marks marked
  apply indecomp
  apply (FreeProductTree.graph_pair_splitting_iff basis z nonabelian).mpr
  refine ⟨Y,p,A,no,?_,edges,?_⟩
  · rintro ⟨y,h⟩
    exact lost ⟨y,fun g _ => h g⟩
  · intro j
    obtain ⟨y,h⟩ := carry (Subgroup.zpowers (z j)) ⟨j,rfl⟩
    exact ⟨y,h (show z j ∈ Subgroup.zpowers (z j) from ⟨1,zpow_one _⟩)⟩

#print axioms no_local_free_split
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
