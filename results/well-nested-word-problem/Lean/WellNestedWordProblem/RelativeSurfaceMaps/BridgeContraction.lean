import WellNestedWordProblem.RelativeSurfaceMaps.RetainedSubtree
import WellNestedWordProblem.RelativeSurfaceMaps.RefinedEdgeGroups

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision SimpleGraph WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q)) (P : Attachment d W s b)
local notation "R" => refinedTree d W s b P
local notation "A" => refinedAction d W s b P

def bridges : Set (Upper R) := {e | e.val.1 ≠ ((R).parent e.val).1}

theorem bridgeInvariant : Invariant R (bridges d W s b P) A := by
  intro g e he
  have ne : ((A).act g e.val).1 ≠ ((A).act g ((R).parent e.val)).1 := by
    rw [refined_collapse,refined_collapse]
    intro eq
    have back := congrArg (a.act g⁻¹) eq
    exact he (by simpa only [←WellNestedWordProblem.BassSerre.act_mul,inv_mul_cancel,act_one] using back)
  rcases moveEdge_spec A g e with ⟨l,r⟩ | ⟨l,r⟩
  · exact fun eq => ne ((congrArg Sigma.fst l).symm.trans (eq.trans (congrArg Sigma.fst r)))
  · exact fun eq => ne ((congrArg Sigma.fst r).symm.trans (eq.symm.trans (congrArg Sigma.fst l)))

noncomputable abbrev contractedAction :=
  action R (bridges d W s b P) A (bridgeInvariant d W s b P)

private theorem lift_fixed (H : Subgroup G) :
    Refinement.Elliptic A H → Refinement.Elliptic (contractedAction d W s b P) H := by
  rintro ⟨x,hx⟩
  refine ⟨project R (bridges d W s b P) x,fun g hg => ?_⟩
  change (contractedAction d W s b P).act g (project R (bridges d W s b P) x) = _
  rw [project_equivariant]
  exact congrArg (project R (bridges d W s b P)) (hx hg)

private theorem protected_fibre (v : V) (u w : Bundle W) (hu : u.1 = v) (hw : w.1 = v) :
    ¬ Contracted R (bridges d W s b P) u w := by
  rintro ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,diff⟩
  · exact diff (hu.trans hw.symm)
  · exact diff (hw.trans hu.symm)

/-- Contracting all bridges preserves the lack of a common fixed point
of a vertex group in its replacement subtree. -/
theorem bridge_contraction_strict (v : V) (split : ¬ ∃ u : W (orbitOf a v),
    ∀ h : Fix a v, (b (orbitOf a v)).act (toHome d v h) u = u) :
    ¬ Refinement.Elliptic (contractedAction d W s b P) (Fix a v) := by
  intro fix
  let S : Set (Bundle W) := {x | x.1 = v}
  let put (u : W (orbitOf a v)) : S := ⟨place W v u,rfl⟩
  let inc : graph (s (orbitOf a v)) →g (graph R).induce S :=
    ⟨put,fun {x y} ed => inside_adj d W s b P v x y ed⟩
  have connects : ((graph R).induce S).Preconnected := by
    intro x y
    obtain ⟨u,hu⟩ := place_surjective W v x.val x.property
    obtain ⟨w,hw⟩ := place_surjective W v y.val y.property
    have one : put u = x := Subtype.ext hu
    have two : put w = y := Subtype.ext hw
    rw [←one,←two]
    exact ((is_tree (s (orbitOf a v))).connected.preconnected u w).map inc
  have stable (g : G) (hg : g ∈ Fix a v) (x : Bundle W) (hx : x ∈ S) : (A).act g x ∈ S := by
    change ((A).act g x).1 = v
    rw [refined_collapse,show x.1 = v from hx]
    exact hg
  obtain ⟨x,hx,acts⟩ := elliptic_on_retained_subtree R (bridges d W s b P) A
    (bridgeInvariant d W s b P) (Fix a v) S ⟨place W v (s _).root,rfl⟩ connects
    (fun x hx y hy => protected_fibre d W s b P v x y hx hy) stable fix
  obtain ⟨u,hu⟩ := place_surjective W v x hx
  apply split
  refine ⟨u,fun h => place_injective W v ?_⟩
  exact (action_on_fiber d W s b P v u h).symm.trans (hu.symm ▸ acts h.property)

private theorem bottom_of_equiv {H K : Type} [Group H] [Group K] (e : H ≃* K)
    (single : Subsingleton K) : Subsingleton H := e.injective.subsingleton

/-- A simultaneous local refinement with trivial local edge groups
gives a global action with trivial edge groups after contracting
all original bridges. Any globally marked subgroup that fixes a
vertex of the refined action still fixes one in the quotient. -/
theorem bridge_contraction_free
    (local_ : ∀ q (e : Edge (s q)), Subsingleton (Rim (a := b q) e))
    (marks : Set (Subgroup G)) (fixed : ∀ H ∈ marks, Refinement.Elliptic A H) :
    (∀ e : Edge (tree R (bridges d W s b P)),
      Subsingleton (Rim (a := contractedAction d W s b P) e)) ∧
      ∀ H ∈ marks, Refinement.Elliptic (contractedAction d W s b P) H := by
  refine ⟨?_,fun H h => lift_fixed d W s b P H (fixed H h)⟩
  intro e
  obtain ⟨f, keep, stab⟩ := edge_stabilizers R (bridges d W s b P) A
    (bridgeInvariant d W s b P) e.edge
  change Subsingleton ↑(Fix (contractedAction d W s b P) e.src ⊓
    Fix (contractedAction d W s b P) e.dst : Subgroup G)
  rw [stab]
  have down : (R).Adj f.val ((R).parent f.val) := Or.inl ⟨f.property,rfl⟩
  rcases edge_from_set d W s b P down with ⟨v,u,w,ed,ends₁,ends₂⟩ | ⟨j,ends₁,ends₂⟩
  · rw [ends₂,ends₁]
    exact bottom_of_equiv (internalRim d W s b P v u w) (local_ _ ⟨u,w,ed⟩)
  · exfalso
    apply keep
    intro eq
    have same : j.src = j.dst := (congrArg Sigma.fst ends₁).symm.trans
      (eq.trans (congrArg Sigma.fst ends₂))
    exact (show (graph t).Adj j.src j.dst from j.edge).ne same

#print axioms bridge_contraction_strict
#print axioms bridge_contraction_free
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
