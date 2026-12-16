import WellNestedWordProblem.RelativeSurfaceMaps.ExplicitRelativeCyclicActions
import WellNestedWordProblem.RelativeSurfaceMaps.MarkedCylinderStep

/-! A cyclic splitting at a single old vertex suffices for a marked
refinement. All other vertex groups act on a one-point tree. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

private structure LocalTree (K : Type) [Group K] where
  V : Type
  tree : Rooted V
  act : Action K V tree
  no : NoInversion act
  leafless : Subsingleton V ∨ ∀ x, ¬ Pruning.Terminal tree x
  vertices : FiniteOrbits act
  edges : FiniteEdgeOrbits act
  cyclic : ∀ e : Edge tree, Nonempty (Multiplicative ℤ ≃* Rim (a := act) e)

private def point : Rooted PUnit where
  root := PUnit.unit
  parent := id
  height := fun _ => 0
  root_zero := rfl
  zero_root := fun x _ => Subsingleton.elim x .unit
  lower := fun x h => (h (Subsingleton.elim x .unit)).elim

private theorem no_edge {x y : PUnit} : ¬ point.Adj x y := by
  rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h (Subsingleton.elim _ _)

private def pointTree (K : Type) [Group K] : LocalTree K where
  V := PUnit
  tree := point
  act := {
    act := fun _ _ => .unit
    unit := fun x => Subsingleton.elim _ x
    mul := fun _ _ _ => rfl
    edge := by intro _ x y h; exact (no_edge h).elim }
  no := fun _ _ _ h => (no_edge h).elim
  leafless := .inl inferInstance
  vertices := ⟨[.unit],fun x => ⟨.unit,by simp,1,Subsingleton.elim _ x⟩⟩
  edges := ⟨[],fun x => (x.property (Subsingleton.elim _ _)).elim⟩
  cyclic := fun e => (no_edge e.edge).elim

variable {B P J : Type} [Fintype B] [DecidableEq B] [Fintype J]
variable (S : CyclicDecomposition B 0)

local notation "F" => FreeGroup B
local notation "A" => S.atlas
local notation "d" => S.atlas.domain

/-- A relative cyclic action at a single vertex yields an allowed
marked step whenever the incident edge groups and the placed
peripheral elements remain elliptic. -/
theorem one_vertex_cyclic_step
    (v : S.V) (old : (A).side (orbitOf S.act v) = true)
    (u : J → Fix S.act ((d).point (orbitOf S.act v))) (uLive : ∀ j, u j ≠ 1)
    (irreducible : let _ := S.decideBasis (orbitOf S.act v)
      ¬ HasFreeSplitting (fun j => (S.basis (orbitOf S.act v) (u j)).toWord))
    (localAction : RelativeCyclicTree u)
    (mark : P → F)
    (covered : ∀ j, direction (u j : F) ∈ edgeSupport S.act ∨
      ∃ p, direction (u j : F) = direction (mark p))
    (ports : ∀ e : Edge S.tree, ∀ h : orbitOf S.act e.src = orbitOf S.act v,
      ∃ x, ∀ g : Rim (a := S.act) e,
        localAction.action.act (cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) h)
          (leftRim d e g)) x = x)
    (placed : ∀ p, ∃ (x : S.V) (hx : mark p ∈ Fix S.act x),
      ∀ h : orbitOf S.act x = orbitOf S.act v,
        ∃ y, localAction.action.act (cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) h)
          (toHome d x ⟨mark p,hx⟩)) y = y)
    (baseLeafless : ∀ x, ¬ Pruning.Terminal S.tree x)
    (baseCyclic : ∀ e : Edge S.tree, Nonempty (Multiplicative ℤ ≃* Rim (a := S.act) e)) :
    ∃ T : CyclicDecomposition B 0, CyclicDecomposition.markedStep mark S T ∧
      (∀ x, ¬ Pruning.Terminal T.tree x) ∧
      ∀ p, Elliptic T.act (Subgroup.zpowers (mark p)) := by
  classical
  let o := orbitOf S.act v
  let K (q : Orbit S.act) := Fix S.act ((d).point q)
  let chosen : LocalTree (K o) :=
    ⟨localAction.V,localAction.tree,localAction.action,localAction.no_inversion,
      .inr localAction.leafless,localAction.finite_vertices,localAction.finite_edges,localAction.cyclic_edges⟩
  let localTrees (q : Orbit S.act) : LocalTree (K q) :=
    if h : q = o then h.symm ▸ chosen else pointTree (K q)
  have localHere : localTrees o = chosen := by simp only [localTrees,dite_eq_left (rfl : o = o)]
  have elliptic (q : Orbit S.act) {L : Type} (f : L → K q)
      (h : ∀ eq : q = o, ∃ x, ∀ j, localAction.action.act
        (cast (congrArg (fun w => (K w : Type)) eq) (f j)) x = x) :
      ∃ x : (localTrees q).V, ∀ j, (localTrees q).act.act (f j) x = x := by
    by_cases eq : q = o
    · subst q
      rw [localHere]
      exact h rfl
    · have single : Subsingleton (localTrees q).V := by
        simp only [localTrees,dite_eq_right eq]
        exact inferInstanceAs (Subsingleton PUnit)
      exact ⟨(localTrees q).tree.root,fun _ => single.elim _ _⟩
  refine marked_cylinder_step S (fun q => (localTrees q).V) (fun q => (localTrees q).tree)
    (fun q => (localTrees q).act) mark (fun e => elliptic _ (leftRim d e) (ports e)) baseLeafless
    (fun q => (localTrees q).no) (fun q => (localTrees q).leafless)
    (fun q => (localTrees q).vertices) (fun q => (localTrees q).edges) baseCyclic
    (fun q => (localTrees q).cyclic) v old ?_ u uLive irreducible covered ?_
  · intro h
    apply localAction.no_global_fixed
    change ∃ x : (localTrees o).V, ∀ g : Fix S.act v, (localTrees o).act.act (toHome d v g) x = x at h
    obtain ⟨x,here⟩ : ∃ x, ∀ g : Fix S.act v, localAction.action.act (toHome d v g) x = x := by
      rwa [localHere] at h
    refine ⟨x,fun g => ?_⟩
    obtain ⟨g',rfl⟩ := toHome_surjective d v g
    exact here g'
  · intro p
    obtain ⟨x,hx,here⟩ := placed p
    obtain ⟨y,hy⟩ := elliptic _ (fun _ : PUnit => toHome d x ⟨mark p,hx⟩)
      (fun eq => (here eq).imp fun _ fix _ => fix)
    exact ⟨x,hx,y,hy .unit⟩

#print axioms one_vertex_cyclic_step
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
