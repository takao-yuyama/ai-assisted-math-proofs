import WellNestedWordProblem.RelativeSurfaceMaps.AttachMarkedLeaves
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCyclicTreeData

/-! Finite lists of vertex and edge orbits persist when equivariant
families of leaves are attached. The old vertex orbits embed. -/

namespace MullerSchupp.GroupTree.Leaves

open WNPlane.FreeFactors WellNestedWordProblem.BassSerre MullerSchupp.GroupTreeSubdivision
attribute [local instance] WNPlane.projectInstance

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V}
variable (a : Action G V t) (at_ : P → V)
variable (compat : ∀ (g : G) (p : P), at_ (g • p) = a.act g (at_ p))

local notation "T" => tree t at_
local notation "A" => action a at_ compat

/-- The orbit of an original vertex in the extended action. -/
def oldOrbit : Orbit a → Orbit A :=
  Quotient.lift (fun v => orbitOf A (.inl v)) (by
    rintro x y ⟨g,h⟩
    apply Quotient.sound
    exact ⟨g,congrArg Sum.inl h⟩)

@[simp] theorem oldOrbit_apply (v : V) :
    oldOrbit a at_ compat (orbitOf a v) = orbitOf A (.inl v) := rfl

theorem oldOrbit_injective : Function.Injective (oldOrbit a at_ compat) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun v w eq => ?_)
  obtain ⟨g,h⟩ : ∃ g, (A).act g (.inl v) = .inl w := Quotient.exact eq
  exact Quotient.sound ⟨g,Sum.inl.inj h⟩

/-- Extend a coloring of the old vertices by one color for all new leaves. -/
def side (color : Orbit a → Bool) : Orbit A → Bool :=
  Quotient.lift (Sum.elim (color ∘ orbitOf a) (fun _ => false)) (by
    rintro (v|p) w ⟨g,rfl⟩
    · exact congrArg color (orbit_act a g v).symm
    · rfl)

@[simp] theorem side_old (color : Orbit a → Bool) (v : V) :
    side a at_ compat color (orbitOf A (.inl v)) = color (orbitOf a v) := rfl

@[simp] theorem side_leaf (color : Orbit a → Bool) (p : P) :
    side a at_ compat color (orbitOf A (.inr p)) = false := rfl

def oldEdge (e : Edge t) : Edge T := ⟨.inl e.src,.inl e.dst,(same_adjacency at_).mpr e.edge⟩

theorem old_rim (e : Edge t) :
    Rim (a := A) (oldEdge at_ e) = Rim (a := a) e := by
  change Fix A (.inl e.src) ⊓ Fix A (.inl e.dst) = _
  rw [fix_old,fix_old]

private theorem oldEdge_move (g : G) (e : Edge t) :
    oldEdge at_ (a.onEdge g e) = (A).onEdge g (oldEdge at_ e) := Edge.ext rfl rfl

private theorem newEdge_move (g : G) (p : P) :
    newEdge at_ (g • p) = (A).onEdge g (newEdge at_ p) := Edge.ext (congrArg Sum.inl (compat g p)) rfl

variable {J : Type} [Fintype J] (seeds : J → P)
variable (covers : ∀ p : P, ∃ (i : J) (g : G), g • seeds i = p)

include covers in
theorem finite_vertices (finite : FiniteOrbits a) : FiniteOrbits A := by
  classical
  obtain ⟨vs,old⟩ := finite
  refine ⟨vs.map Sum.inl ++ (Finset.univ.toList.map (fun i => Sum.inr (seeds i))),?_⟩
  rintro (x|p)
  · obtain ⟨v,mem,g,rfl⟩ := old x
    exact ⟨.inl v,List.mem_append_left _ (List.mem_map.mpr ⟨v,mem,rfl⟩),g,rfl⟩
  · obtain ⟨i,g,eq⟩ := covers p
    exact ⟨.inr (seeds i),List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩),g,congrArg Sum.inr eq⟩

include covers in
theorem finite_edges (finite : FiniteEdgeOrbits a) : FiniteEdgeOrbits A := by
  classical
  let _ := WellNestedWordProblem.BassSerre.finite_edge_classes finite
  let _ := Fintype.ofFinite (EdgeClass a)
  let d := connectedDomain a
  let representativeEdge : EdgeClass a ⊕ J → Edge T :=
    Sum.elim (fun q => oldEdge at_ (representative d q)) (fun i => newEdge at_ (seeds i))
  apply WellNestedWordProblem.RelativeSurfaceMaps.Refinement.finite_edges_of_representatives A representativeEdge
  rintro ⟨x|p,y|q,adj⟩
  · let e : Edge t := ⟨x,y,(same_adjacency at_).mp adj⟩
    obtain ⟨c,g,b,eq⟩ := presented d e
    cases b
    · refine ⟨.inl c,g,.inr ?_⟩
      exact (oldEdge_move a at_ compat g ((representative d c).rev)).symm.trans (congrArg (oldEdge at_) eq)
    · refine ⟨.inl c,g,.inl ?_⟩
      exact (oldEdge_move a at_ compat g (representative d c)).symm.trans (congrArg (oldEdge at_) eq)
  · obtain ⟨i,g,eq⟩ := covers q
    have atX := (adjacent_leaf at_).mp adj
    subst x
    exact ⟨.inr i,g,.inl ((newEdge_move a at_ compat g (seeds i)).symm.trans (congrArg (newEdge at_) eq))⟩
  · obtain ⟨i,g,eq⟩ := covers p
    have atY := (leaf_adjacent at_).mp adj
    subst y
    exact ⟨.inr i,g,.inr (congrArg Edge.rev
      ((newEdge_move a at_ compat g (seeds i)).symm.trans (congrArg (newEdge at_) eq)))⟩
  · exact (not_adjacent_leaves at_ adj).elim

/-- Adding leaves preserves the absence of a global fixed point. -/
theorem no_global_fixed (moves : ¬ ∃ v, ∀ g, a.act g v = v) :
    ¬ ∃ v, ∀ g, (A).act g v = v := by
  rintro ⟨x|p,fixed⟩
  · exact moves ⟨x,fun g => Sum.inl.inj (fixed g)⟩
  · apply moves
    refine ⟨at_ p,fun g => ?_⟩
    exact (compat g p).symm.trans (congrArg at_ (Sum.inr.inj (fixed g)))

end MullerSchupp.GroupTree.Leaves

#print axioms MullerSchupp.GroupTree.Leaves.finite_edges
#print axioms MullerSchupp.GroupTree.Leaves.no_global_fixed
