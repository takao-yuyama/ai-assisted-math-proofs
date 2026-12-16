import WellNestedWordProblem.FiniteCyclicHierarchy.Classification
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalForest

/-! Operations on finite hierarchies. Finite vertex orbits let one combine
hierarchies for the stabilizers of representatives, even when the covering
tree has infinitely many vertices. -/

namespace WellNestedWordProblem.Classification

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors
open WellNestedWordProblem.Geometry.CyclicStabilizers (CyclicSplitting)
attribute [local instance] WNPlane.projectInstance

variable {G H V : Type} [Group G] [Group H] {t : Rooted V}

/-- Change the acting group along an isomorphism. -/
def reindexAction (a : Action G V t) (e : H ≃* G) : Action H V t where
  act g := a.act (e g)
  unit v := by change a.act (e 1) v = v; rw [map_one]; exact a.unit v
  mul g h v := by change a.act (e (g * h)) v = _; rw [map_mul]; exact a.mul _ _ _
  edge g {v w} h := a.edge (e g) h

private theorem reindex_vertices (a : Action G V t) (e : H ≃* G)
    (hv : FiniteOrbits a) : FiniteOrbits (reindexAction a e) := by
  obtain ⟨vs, all⟩ := hv
  refine ⟨vs, fun x => ?_⟩
  obtain ⟨v, mem, g, atX⟩ := all x
  exact ⟨v, mem, e.symm g, by simpa only [reindexAction, e.apply_symm_apply] using atX⟩

private theorem reindex_edges (a : Action G V t) (e : H ≃* G)
    (he : FiniteEdgeOrbits a) : FiniteEdgeOrbits (reindexAction a e) := by
  obtain ⟨es, all⟩ := he
  refine ⟨es, fun x => ?_⟩
  obtain ⟨u, mem, g, atX⟩ := all x
  refine ⟨u, mem, e.symm g, ?_⟩
  have endpoints := moveEdge_spec (reindexAction a e) (e.symm g) u
  simp only [reindexAction, e.apply_symm_apply] at endpoints
  exact (ends_unique t endpoints (moveEdge_spec a g u)).trans atX

theorem reindex_unfixed (a : Action G V t) (e : H ≃* G)
    (hu : ¬∃ v, ∀ g, a.act g v = v) : ¬∃ v, ∀ h, (reindexAction a e).act h v = v := by
  rintro ⟨v, fixed⟩
  apply hu
  exact ⟨v, fun g => by simpa only [reindexAction, e.apply_symm_apply] using fixed (e.symm g)⟩

private noncomputable def comapEquiv (e : H ≃* G) (K : Subgroup G) :
    K.comap e.toMonoidHom ≃* K :=
  MulEquiv.ofBijective (e.toMonoidHom.subgroupComap K)
    ⟨e.toMonoidHom.subgroupComap_injective K e.injective,
      e.toMonoidHom.subgroupComap_surjective K e.surjective⟩

private theorem splitting_of_mulEquiv (e : G ≃* H) (splitting : CyclicSplitting G) :
    CyclicSplitting H := by
  obtain ⟨X, D, a, no, vertices, edges, unfixed, cyclic⟩ := splitting
  refine ⟨X, D, reindexAction a e.symm, fun g => no (e.symm g),
    reindex_vertices a e.symm vertices, reindex_edges a e.symm edges,
    reindex_unfixed a e.symm unfixed, ?_⟩
  intro u v adjacent
  obtain ⟨f⟩ := cyclic u v adjacent
  exact ⟨f.trans (comapEquiv e.symm (Fix a u ⊓ Fix a v)).symm⟩

namespace FiniteCyclicHierarchy

theorem _root_.WellNestedWordProblem.FiniteCyclicHierarchy.mono {height bound : ℕ} (h : FiniteCyclicHierarchy G height) (le : height ≤ bound) :
    FiniteCyclicHierarchy G bound := by
  induction h generalizing bound with
  | trivial small => exact .trivial small
  | cyclic cyclic => exact .cyclic cyclic
  | rigid indecomp unsplit => exact .rigid indecomp unsplit
  | split a no vertices edges unfixed cyclic _ ih =>
    cases bound with
    | zero => omega
    | succ n =>
      exact .split a no vertices edges unfixed cyclic (fun v => ih v (Nat.le_of_succ_le_succ le))

/-- A hierarchy transports along any group isomorphism without increasing its height. -/
theorem _root_.WellNestedWordProblem.FiniteCyclicHierarchy.of_mulEquiv {height : ℕ} (h : FiniteCyclicHierarchy G height) :
    ∀ {K : Type} [Group K], (G ≃* K) → FiniteCyclicHierarchy K height := by
  induction h with
  | trivial small =>
    intro K _ e
    let := small
    exact .trivial (e.symm.injective.subsingleton)
  | cyclic cyclic =>
    intro K _ e
    obtain ⟨f⟩ := cyclic
    exact .cyclic ⟨f.trans e⟩
  | rigid indecomp unsplit =>
    intro K _ e
    refine .rigid (fun d => indecomp {d with iso := d.iso.trans e.symm}) ?_
    exact fun s => unsplit (splitting_of_mulEquiv e.symm s)
  | split a no vertices edges unfixed cyclic _ ih =>
    intro K _ e
    refine .split (reindexAction a e.symm) (fun g => no (e.symm g))
      (reindex_vertices a e.symm vertices) (reindex_edges a e.symm edges)
      (reindex_unfixed a e.symm unfixed) ?_ (fun v => ih v (comapEquiv e.symm (Fix a v)).symm)
    intro u v adjacent
    let := cyclic u v adjacent
    let f := (comapEquiv e.symm (Fix a u ⊓ Fix a v)).symm
    exact isCyclic_of_surjective f.toMonoidHom f.surjective

/-- A finite set of orbit representatives suffices to bound all child heights. -/
theorem _root_.WellNestedWordProblem.FiniteCyclicHierarchy.exists_of_split (a : Action G V t) (no : NoInversion a)
    (vertices : FiniteOrbits a) (edges : FiniteEdgeOrbits a)
    (unfixed : ¬ ∃ v, ∀ g, a.act g v = v)
    (cyclic : ∀ x y, t.Adj x y → IsCyclic (Fix a x ⊓ Fix a y : Subgroup G))
    (children : ∀ v, ∃ height, FiniteCyclicHierarchy (Fix a v) height) :
    ∃ height, FiniteCyclicHierarchy G height := by
  classical
  choose height tree using children
  obtain ⟨reps, locates⟩ := vertices
  refine ⟨reps.toFinset.sup height + 1, .split a no ⟨reps, locates⟩ edges unfixed cyclic ?_⟩
  intro v
  obtain ⟨u, mem, g, moves⟩ := locates v
  let := WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction a
  let e : Fix a u ≃* Fix a v := MulAction.stabilizerEquivStabilizer moves.symm
  exact ((tree u).of_mulEquiv e).mono (Finset.le_sup (List.mem_toFinset.mpr mem))

/-- A group without a finite hierarchy has a vertex stabilizer without one
in every nontrivial cocompact splitting over cyclic groups. -/
theorem _root_.WellNestedWordProblem.FiniteCyclicHierarchy.exists_bad_stabilizer (a : Action G V t) (no : NoInversion a)
    (vertices : FiniteOrbits a) (edges : FiniteEdgeOrbits a)
    (unfixed : ¬ ∃ v, ∀ g, a.act g v = v)
    (cyclic : ∀ x y, t.Adj x y → IsCyclic (Fix a x ⊓ Fix a y : Subgroup G))
    (bad : ¬ ∃ height, FiniteCyclicHierarchy G height) :
    ∃ v, ¬ ∃ height, FiniteCyclicHierarchy (Fix a v) height := by
  contrapose! bad
  exact FiniteCyclicHierarchy.exists_of_split a no vertices edges unfixed cyclic bad

end FiniteCyclicHierarchy
end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.mono
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.of_mulEquiv
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.exists_of_split
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.exists_bad_stabilizer
