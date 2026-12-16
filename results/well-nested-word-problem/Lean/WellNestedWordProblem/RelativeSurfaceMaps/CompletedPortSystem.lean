import WellNestedWordProblem.RelativeSurfaceMaps.CompletedStarSplittings
import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedPortCharts
import WNBassVertexBasis
import WNBassVertexBasis

/-! Choose normalized charts at all noncyclic vertices of a completed
terminal decomposition. Their ports are relatively freely indecomposable
and admit neither of the explicit relative cyclic decompositions. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {E I : Type} {D : CyclicDecomposition E 0} {mark : I → FreeGroup E}
variable (fixed : ∀ i, ∃ v, D.act.act (mark i) v = v)

local notation "B" => D.atlas.extendedAction mark fixed
local notation "d" => D.atlas.domain

variable (R : Atlas (D.atlas.extendedAction mark fixed)) (sideR : R.side = D.atlas.extendedSide mark fixed)

theorem Star.extendedOrbit_surjective :
    Function.Surjective (fun s : Star D => s.extendedOrbit fixed R sideR) := by
  intro o
  let v := R.domain.point o.val
  have old : R.side (orbitOf B v) = true := by rw [R.domain.class_point]; exact o.property
  cases eq : v with
  | inr p =>
    rw [sideR,eq] at old
    contradiction
  | inl x =>
    have xOld : D.atlas.side (orbitOf D.act x) = true := by
      rw [sideR,eq] at old
      exact old
    let s : Star D := ⟨x,xOld⟩
    refine ⟨s,Subtype.ext ?_⟩
    let g := coord d x
    have hit : (B).act g (.inl ((d).point s.orbit)) = .inl x :=
      congrArg Sum.inl (locates d x)
    change orbitOf B (.inl ((d).point s.orbit)) = o.val
    rw [← orbit_act B g (.inl ((d).point s.orbit)),hit,← eq,R.domain.class_point]

/-- The finite free bases and normalized port charts used together in
the marked decomposition. -/
structure CompletedPortSystem where
  X : R.Old → Type
  finite : ∀ o, Fintype (X o)
  compare : ∀ o, DecidableEq (X o)
  nontrivial : ∀ o, Nontrivial (X o)
  chart : ∀ o, Atlas.NormalizedPortChart R o (X o)

variable (sites : MarkSites D mark)
variable (live : ∀ i, mark i ≠ 1)
variable (cyclic : ∀ x : FreeGroup E, x ≠ 1 → IsCyclic (Atlas.Cyclic x))
variable (tf : ∀ x : FreeGroup E, IsOfFinOrder x → x = 1)

include live cyclic tf sideR in
theorem completed_port_system
    (terminal : ∀ s : Star D,
      let _ := D.decideBasis s.orbit
      (¬ HasFreeSplitting (fun j => ((D.basis s.orbit) (s.element sites j)).toWord)) ∧
      IsEmpty (RelativeCyclicTree (s.element sites))) :
    Nonempty (CompletedPortSystem fixed R) := by
  classical
  choose origin hits using Star.extendedOrbit_surjective fixed R sideR
  let alphabet (o : R.Old) := D.X ((origin o).orbit)
  have charts (o : R.Old) : Nonempty (Atlas.NormalizedPortChart R o (alphabet o)) := by
    let s := origin o
    let _ : Fintype (alphabet o) := D.finiteBasis s.orbit
    let _ : DecidableEq (alphabet o) := D.decideBasis s.orbit
    let f := s.extendedHome fixed R sideR
    let e := f.symm.trans (D.basis s.orbit)
    have h := terminal s
    have chart := R.normalized_port_chart (s.extendedOrbit fixed R sideR) e
      (s.extended_ports_nonsplit sites fixed live cyclic tf R sideR e h.1)
      (s.extended_ports_no_cyclic sites fixed live cyclic tf R sideR h.2)
    have match_o : s.extendedOrbit fixed R sideR = o := hits o
    exact (congrArg (fun q : R.Old => Nonempty (Atlas.NormalizedPortChart R q (alphabet o))) match_o).mp chart
  exact ⟨{
    X := alphabet
    finite := fun o => D.finiteBasis ((origin o).orbit)
    compare := fun o => D.decideBasis ((origin o).orbit)
    nontrivial := fun o => WellNestedWordProblem.BassSerre.CyclicVertex.many_basis (D.basis ((origin o).orbit)) (D.nonabelian (origin o).oldOrbit)
    chart := fun o => (charts o).some }⟩

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.completed_port_system
