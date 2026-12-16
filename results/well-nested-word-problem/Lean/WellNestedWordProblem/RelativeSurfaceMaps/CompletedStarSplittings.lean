import WellNestedWordProblem.RelativeSurfaceMaps.MarkedTreeIncidences
import WellNestedWordProblem.RelativeSurfaceMaps.AlgebraicFreeSplitting
import WellNestedWordProblem.RelativeSurfaceMaps.RefinedEdgeGroups

/-! A relative splitting of the incident groups in the completed
decomposition would also split the corresponding original star. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {E I : Type}
variable {D : CyclicDecomposition E 0} {mark : I → FreeGroup E}
variable (sites : MarkSites D mark) (s : Star D)
variable (fixed : ∀ i, ∃ v, D.act.act (mark i) v = v)
variable (live : ∀ i, mark i ≠ 1)
variable (cyclic : ∀ x : FreeGroup E, x ≠ 1 → IsCyclic (Atlas.Cyclic x))
variable (tf : ∀ x : FreeGroup E, IsOfFinOrder x → x = 1)

local notation "B" => D.atlas.extendedAction mark fixed
local notation "T" => D.atlas.extendedTree mark fixed
local notation "homeV" => D.atlas.domain.point s.orbit

variable (R : Atlas (D.atlas.extendedAction mark fixed))
variable (sideR : R.side = D.atlas.extendedSide mark fixed)

noncomputable def Star.extendedOrbit : R.Old :=
  ⟨orbitOf B (.inl homeV),by
    rw [sideR]
    change D.atlas.side (orbitOf D.act homeV) = true
    rw [D.atlas.domain.class_point]
    exact s.old⟩

local notation "o" => s.extendedOrbit fixed R sideR
local notation "K" => Fix B (R.domain.point (Subtype.val o))

/-- Identify the original star stabilizer with the new representative
of its orbit through the actual embedded old vertex. -/
noncomputable def Star.extendedHome : s.group ≃* K := by
  let v : D.atlas.ExtendedVertex mark := .inl homeV
  let eq : Fix B v = s.group := Leaves.fix_old _ _ homeV
  exact (MulEquiv.subgroupCongr eq.symm).trans (MulEquiv.ofBijective (toHome R.domain v)
    ⟨toHome_injective R.domain v,toHome_surjective R.domain v⟩)

include live cyclic tf in
theorem Star.mark_fixed_by_extended_ports {X : Type} {x : Rooted X} (a : Action K X x)
    (localPorts : ∀ p : R.Port o, ∃ v, a.act (R.rim o p) v = v) (j : s.Label sites) :
    ∃ v, a.act (s.extendedHome fixed R sideR (s.element sites j)) v = v := by
  obtain ⟨w,edge,pin⟩ := s.label_on_extended_edge sites fixed live cyclic tf j
  let newEdge : Edge T := ⟨.inl homeV,w,edge⟩
  let u : Rim (a := B) newEdge := ⟨s.element sites j,congrArg Sum.inl (s.element sites j).property,pin⟩
  obtain ⟨v,all⟩ := atlas_ports_elliptic R o a localPorts newEdge rfl
  refine ⟨v,?_⟩
  have reading : s.extendedHome fixed R sideR (s.element sites j) = leftRim R.domain newEdge u := by
    apply Subtype.ext
    rfl
  rw [reading]
  exact all u

include live cyclic tf in
theorem Star.relative_tree_of_extended_ports
    (S : RelativeCyclicTree (R.rim o)) : Nonempty (RelativeCyclicTree (s.element sites)) := by
  let e := s.extendedHome fixed R sideR
  let Q : RelativeCyclicTree (e ∘ s.element sites) := {
    V := S.V
    tree := S.tree
    action := S.action
    no_inversion := S.no_inversion
    leafless := S.leafless
    finite_vertices := S.finite_vertices
    finite_edges := S.finite_edges
    no_global_fixed := S.no_global_fixed
    cyclic_edges := S.cyclic_edges
    fixed_mark := s.mark_fixed_by_extended_ports sites fixed live cyclic tf R sideR S.action S.fixed_mark }
  exact ⟨Q.pull e⟩

include live cyclic tf in
/-- No cyclic refinement survives completion of a terminal star. -/
theorem Star.extended_ports_no_cyclic
    (terminal : IsEmpty (RelativeCyclicTree (s.element sites))) :
    IsEmpty (RelativeCyclicTree (R.rim o)) :=
  ⟨fun S => (s.relative_tree_of_extended_ports sites fixed live cyclic tf R sideR S).elim terminal.false⟩

include live cyclic tf in
/-- Relative free indecomposability survives the completion as well. -/
theorem Star.extended_ports_nonsplit {Y : Type} [DecidableEq Y]
    (basis : K ≃* FreeGroup Y)
    (nonsplit : let _ := D.decideBasis s.orbit
      ¬ HasFreeSplitting (fun j => ((D.basis s.orbit) (s.element sites j)).toWord)) :
    ¬ HasFreeSplitting (fun p => (basis (R.rim o p)).toWord) := by
  let _ := D.decideBasis s.orbit
  intro split
  obtain ⟨V,r,a,no,nf,trivial,carry⟩ :=
    WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.graph_pair_model basis (R.rim o) split
  let e := s.extendedHome fixed R sideR
  let b := RelativeCyclicTree.pullAction a e
  apply nonsplit
  apply (WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.graph_pair_splitting_iff (D.basis s.orbit)
    (s.element sites) (D.nonabelian s.oldOrbit)).mpr
  refine ⟨V,r,b,?_,?_,?_,?_⟩
  · intro g x y h fx fy
    exact no (e g) x y h fx fy
  · rintro ⟨v,all⟩
    apply nf
    refine ⟨v,fun g => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective g
    exact all u
  · intro q
    let _ := trivial q
    exact (RelativeCyclicTree.pullRim a e q).injective.subsingleton
  · exact s.mark_fixed_by_extended_ports sites fixed live cyclic tf R sideR a carry

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Star.extended_ports_no_cyclic
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Star.extended_ports_nonsplit
