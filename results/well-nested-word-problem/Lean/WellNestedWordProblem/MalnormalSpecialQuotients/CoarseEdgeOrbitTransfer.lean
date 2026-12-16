import WellNestedWordProblem.MalnormalSpecialQuotients.ProperOrbitBankIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformMalnormalOverlap

/-! When an edge subgroup acts on both adjacent pieces, points
of the edge near one piece have a uniformly bounded distance
from the other. Finite orbit banks control the coarse intersection. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {D : Distance V}

theorem orbit_bank_for_metric_neighborhood
    (iso : ∀ (g : G) (x y : V),D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x r,{y | D.d y x≤r}.Finite)
    {P : Subgroup G} {S : Set V} (bank : HasOrbitBank P S) (r : ℕ) :
    HasOrbitBank P (Superconvex.neighborhood D S r) := by
  obtain ⟨I,finiteI,s,read⟩ := bank
  let _ : Finite I := finiteI
  obtain ⟨J,finiteJ,sites,geom⟩ := finite_orbit_bank_for_thickening iso proper P s r
  exact ⟨J,finiteJ,sites,geom.trans (congrArg (fun T=>Superconvex.neighborhood D T r) read)⟩

theorem coarse_edge_transfer_of_orbit_banks
    (iso : ∀ (g : G) (x y : V),D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x r,{y | D.d y x≤r}.Finite)
    (stabs : ∀ v : V,Finite (MulAction.stabilizer G v))
    {L P : Subgroup G} {A S T : Set V} (edgeBank : HasOrbitBank L A)
    (sourceBank : HasOrbitBank P S) (atTarget : T.Nonempty)
    (preserve : ∀ (g : (L⊓P : Subgroup G)) {x : V},x∈T → g.val • x∈T) (r : ℕ) :
    ∃ B,∀ z∈A,z∈Superconvex.neighborhood D S r → z∈Superconvex.neighborhood D T B := by
  classical
  obtain ⟨I,finiteI,root,read⟩ := intersect_orbit_banks_of_finite_stabilizers stabs edgeBank
    (orbit_bank_for_metric_neighborhood iso proper sourceBank r)
  let _ : Finite I := finiteI
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨a,ha⟩ := atTarget
  let bound := Finset.univ.sup (fun i : I=>D.d (root i) a)
  refine ⟨bound,?_⟩
  intro z hz hS
  obtain ⟨j,g,rfl⟩ := read.symm ▸ (show z∈A∩Superconvex.neighborhood D S r from ⟨hz,hS⟩)
  refine ⟨g.val • a,preserve g ha,?_⟩
  rw [iso]
  exact Finset.le_sup (f:=fun i=>D.d (root i) a) (Finset.mem_univ j)

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.coarse_edge_transfer_of_orbit_banks
