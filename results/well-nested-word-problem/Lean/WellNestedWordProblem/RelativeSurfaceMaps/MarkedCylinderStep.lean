import WellNestedWordProblem.RelativeSurfaceMaps.AssembledCylinderStep
import WellNestedWordProblem.RelativeSurfaceMaps.MarkedRefinementTermination

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {B P J : Type} [Fintype B] [DecidableEq B] [Fintype J]
variable (S : CyclicDecomposition B 0)
local notation "F" => FreeGroup B
local notation "d" => S.atlas.domain
variable (W : Orbit S.act → Type) (s : ∀ q, Rooted (W q))

/-- An actual relative cyclic refinement of a leafless decomposition
can be used as an allowed step in the marked termination theorem.
The marked cyclic subgroups with specified local fixed points
remain elliptic in the resulting pruned cylinder tree. -/
theorem marked_cylinder_step
    (b : ∀ q : Orbit S.act, MullerSchupp.GroupTree.Action (Fix S.act ((d).point q)) (W q) (s q))
    (mark : P → F)
    (relative : ∀ e : Edge S.tree, ∃ u : W (orbitOf S.act e.src),
      ∀ g : Rim (a := S.act) e, (b (orbitOf S.act e.src)).act (leftRim d e g) u = u)
    (baseLeafless : ∀ x, ¬ WellNestedWordProblem.BassSerre.Pruning.Terminal S.tree x)
    (localNo : ∀ (q : Orbit S.act), MullerSchupp.GroupTree.NoInversion (G := Fix S.act ((d).point q)) (b q))
    (localLeafless : ∀ (q : Orbit S.act), Subsingleton (W q) ∨ ∀ w, ¬ WellNestedWordProblem.BassSerre.Pruning.Terminal (s q) w)
    (localV : ∀ (q : Orbit S.act), FiniteOrbits (G := Fix S.act ((d).point q)) (b q))
    (localE : ∀ (q : Orbit S.act), FiniteEdgeOrbits (G := Fix S.act ((d).point q)) (b q))
    (baseCyclic : ∀ e : Edge S.tree, Nonempty (Multiplicative ℤ ≃* Rim (a := S.act) e))
    (localCyclic : ∀ (q : Orbit S.act) (e : Edge (s q)),
      Nonempty (Multiplicative ℤ ≃* Rim (G := Fix S.act ((d).point q)) (a := b q) e))
    (v : S.V) (old : S.atlas.side (orbitOf S.act v) = true)
    (split : ¬ ∃ u : W (orbitOf S.act v),
      ∀ h : Fix S.act v, (b (orbitOf S.act v)).act (toHome d v h) u = u)
    (u : J → Fix S.act ((d).point (orbitOf S.act v))) (uLive : ∀ j, u j ≠ 1)
    (irreducible : let _ := S.decideBasis (orbitOf S.act v)
      ¬ HasFreeSplitting (fun j => (S.basis (orbitOf S.act v) (u j)).toWord))
    (covered : ∀ j, direction (u j : F) ∈ edgeSupport S.act ∨
      ∃ p, direction (u j : F) = direction (mark p))
    (placed : ∀ p, ∃ (x : S.V) (at_ : mark p ∈ Fix S.act x) (y : W (orbitOf S.act x)),
      (b (orbitOf S.act x)).act (toHome d x ⟨mark p,at_⟩) y = y) :
    ∃ T : CyclicDecomposition B 0, CyclicDecomposition.markedStep mark S T ∧
      (∀ x, ¬ WellNestedWordProblem.BassSerre.Pruning.Terminal T.tree x) ∧
      ∀ p, Elliptic T.act (Subgroup.zpowers (mark p)) := by
  classical
  obtain ⟨pins⟩ := attachment_of_relative d W s b relative
  let raw := refinedAction d W s b pins
  let _ : Group.FG F := Group.fg_def.mpr ⟨Finset.univ.image (@FreeGroup.of B),by
    simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using FreeGroup.closure_range_of B⟩
  have language := WellNestedWordProblem.hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup (G := F)
    ⟨⊤,inferInstance,IsFreeGroup.ofMulEquiv (Subgroup.topEquiv (G := F)).symm⟩
  obtain ⟨A,ev,⟨symmetric⟩⟩ := WNPlane.fg_marking F
  let m := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize symmetric)
  have wp := (WellNestedWordProblem.hasWellNestedWordProblem_iff_isWellNestedMCFL m).mp language
  have tf (x : F) (fin : IsOfFinOrder x) : x = 1 := (isOfFinOrder_iff_eq_one x).mp fin
  obtain ⟨Y,t,a,atlas,leafless,distinct,nonabelian,ports,proper,persist,narrow,same,lost⟩ :=
    assembled_cylinder_step d W s b pins m wp S.atlas.no localNo baseLeafless localLeafless
      S.atlas.vertices S.atlas.edges localV localE baseCyclic localCyclic tf
      Refinement.free_centralizer v split
  obtain ⟨X,Xfinite,Xeq,⟨basis⟩⟩ := atlas.choose_finite_bases (fun _ => inferInstance)
  let next : CyclicDecomposition B 0 := {
    V := Y
    tree := t
    act := a
    atlas := atlas
    X := X
    finiteBasis := Xfinite
    decideBasis := Xeq
    basis := basis
    nonabelian := nonabelian
    nonisolated := ports
    markedCenters := Fin.elim0
    reduced := fun c h => Or.inl (proper c h)
    distinct := distinct }
  refine ⟨next,⟨persist,narrow,v,old,lost,J,inferInstance,u,uLive,irreducible,covered⟩,leafless,?_⟩
  intro p
  apply (same (Subgroup.zpowers (mark p))).mpr
  obtain ⟨x,at_,y,fixed⟩ := placed p
  refine ⟨place W x y,Subgroup.zpowers_le.mpr ?_⟩
  have step := action_on_fiber d W s b pins x y ⟨mark p,at_⟩
  exact step.trans (congrArg (place W x) fixed)

#print axioms marked_cylinder_step
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
