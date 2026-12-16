import WellNestedWordProblem.RelativeSurfaceMaps.CoreLeaflessness
import WellNestedWordProblem.RelativeSurfaceMaps.RefinedTreeGeometry

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.Cylinders
open WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance

variable {G V T : Type} [Group G] {t : Rooted V} {a : Action G V t} {ev : T → G}
variable (d : Domain a) (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q)) (P : Attachment d W s b)

local notation "raw" => refinedAction d W s b P
variable (live : LiveEdges (refinedAction d W s b P)) (cyclic : CyclicEdges (refinedAction d W s b P))
variable (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1})

/-- A genuine relative replacement followed by the tree of cylinders
gives a strict decrease of elliptic subgroups and preserves every
ambient edge direction. The same group acts on all three actual trees. -/
theorem strict_cylinder_step
    (baseNo : NoInversion a) (localNo : ∀ q, NoInversion (b q))
    (baseLeafless : ∀ v, ¬ Pruning.Terminal t v)
    (localLeafless : ∀ q, Subsingleton (W q) ∨ ∀ w, ¬ Pruning.Terminal (s q) w)
    (finite : FiniteEdgeOrbits (refinedAction d W s b P))
    (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (centralizers : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    (v : V) (split : ¬ ∃ u : W (orbitOf a v),
      ∀ h : Fix a v, (b (orbitOf a v)).act (toHome d v h) u = u) :
    ∃ (point : Bundle W) (branch : ¬ Pruning.Terminal
      (Cylinders.tree (refinedTree d W s b P) (Cylinders.direction live)) (.inl point)),
      let next := coreAction live cyclic m wp point branch
      edgeSupport a ⊆ edgeSupport next ∧
      (∀ H, Refinement.Elliptic next H → Refinement.Elliptic a H) ∧
      ¬ Refinement.Elliptic next (Fix a v) ∧
      ∀ x, ¬ Pruning.Terminal (core live point branch) x := by
  let rawTree := refinedTree d W s b P
  have no := refined_no_inversion d W s b P baseNo localNo
  have leafless := refined_leafless d W s b P baseLeafless localLeafless
  obtain ⟨x,y,_,ed,_⟩ := Pruning.branch rawTree.root (leafless rawTree.root)
  obtain ⟨e,_⟩ := endpoints rawTree ed
  let c := cylinder rawTree (Cylinders.direction live) e
  obtain ⟨f,_,_,_,_,branch,_⟩ := two_persistent_tips live cyclic m wp tf finite leafless c
  refine ⟨f,branch,?_,?_,?_,core_leafless live cyclic m wp f branch tf finite leafless⟩
  · exact (replacement_monotone a d W s b P).trans
      (core_preserves_support live cyclic m wp f branch tf centralizers finite leafless)
  · intro H h
    exact on_collapse d W s b P H
      ((core_elliptic_iff live cyclic m wp f branch no tf finite leafless H).mp h)
  · intro h
    exact (strict_of_local d W s b P v split).2
      ((core_elliptic_iff live cyclic m wp f branch no tf finite leafless (Fix a v)).mp h)

#print axioms strict_cylinder_step
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
