import WellNestedWordProblem.RelativeSurfaceMaps.InitialMarkedDecomposition
import WellNestedWordProblem.RelativeSurfaceMaps.LocalMarkedPairs

/-! Start with an actual cyclic splitting, and refine until no old
vertex admits a further cyclic action relative to its local marks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {B P : Type} [Fintype B] [DecidableEq B]

local notation "F" => FreeGroup B

structure Carries (D : CyclicDecomposition B 0) (mark : P → F) : Prop where
  leafless : ∀ v, ¬ Pruning.Terminal D.tree v
  no_global_fixed : ¬ ∃ v, ∀ g : F, D.act.act g v = v
  elliptic : ∀ p, Elliptic D.act (Subgroup.zpowers (mark p))

omit [Fintype B] [DecidableEq B] in
theorem Carries.has_sites {D : CyclicDecomposition B 0} {mark : P → F} (c : Carries D mark) :
    Nonempty (MarkSites D mark) := by
  classical
  have site (p : P) : ∃ v, mark p ∈ Fix D.act v := by
    obtain ⟨v,fix⟩ := c.elliptic p
    exact ⟨v,fix (Subgroup.mem_zpowers (mark p))⟩
  choose v vfix using site
  exact ⟨fun p => ⟨v p,vfix p⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem Star.action_of_explicit_splitting {D : CyclicDecomposition B 0} {mark : P → F}
    (sites : MarkSites D mark) (s : Star D)
    (w : Multiword (s.Label sites) (D.X s.orbit))
    (reads : ∀ j, eval (w j) = D.basis s.orbit (s.element sites j))
    (split : RelativeAmalgam w ∨ RelativeHNN w) :
    Nonempty (RelativeCyclicTree (s.element sites)) := by
  obtain ⟨T⟩ := split.elim (RelativeAmalgam.exists_cyclic_tree w) (RelativeHNN.exists_cyclic_tree w)
  have eq : (fun j => eval (w j)) = D.basis s.orbit ∘ s.element sites := funext reads
  rw [eq] at T
  exact ⟨T.pull (D.basis s.orbit)⟩

/-- For a relative freely indecomposable pair, refining any initial
decomposition reaches one in which every old vertex is relatively
freely indecomposable and has no further relative cyclic action of
the kind constructed from the Whitehead alternatives. -/
theorem exists_terminal_stars [Fintype P]
    (mark : P → F) (live : ∀ p, mark p ≠ 1)
    (globalNonabelian : ¬ IsMulCommutative F)
    (global : ¬ HasFreeSplitting (fun p => (mark p).toWord))
    (D : CyclicDecomposition B 0) (start : Carries D mark) :
    ∃ (T : CyclicDecomposition B 0) (_ : Carries T mark) (sites : MarkSites T mark),
      ∀ s : Star T,
        let _ := T.decideBasis s.orbit
        (¬ HasFreeSplitting (fun j => ((T.basis s.orbit) (s.element sites j)).toWord)) ∧
        IsEmpty (RelativeCyclicTree (s.element sites)) := by
  classical
  let step (S T : CyclicDecomposition B 0) := S.markedStep mark T ∧ Carries T mark
  obtain ⟨T,reach,terminal⟩ := exists_terminal_with_markers D mark live step (by
    intro _ _ h
    exact h.1)
  have carry : Carries T mark := by
    induction reach with
    | refl => exact start
    | tail _ h _ => exact h.2
  obtain ⟨sites⟩ := carry.has_sites
  refine ⟨T,carry,sites,fun s => ⟨s.nonsplit sites globalNonabelian global,?_⟩⟩
  refine ⟨fun localAction => terminal ?_⟩
  obtain ⟨next,advance,leaves,carryNext⟩ := s.refine sites globalNonabelian global live localAction carry.leafless
  refine ⟨next,advance,leaves,?_,carryNext⟩
  rintro ⟨x,all⟩
  obtain ⟨_,_,gone,_⟩ := advance.2.2
  exact gone ⟨x,fun g _ => all g⟩

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Carries.has_sites
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Star.action_of_explicit_splitting
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.exists_terminal_stars
