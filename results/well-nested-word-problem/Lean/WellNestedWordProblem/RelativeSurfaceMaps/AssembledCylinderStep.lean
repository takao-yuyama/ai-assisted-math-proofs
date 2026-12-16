import WellNestedWordProblem.RelativeSurfaceMaps.StrictCylinderStep
import WellNestedWordProblem.RelativeSurfaceMaps.RefinementOrbits
import WellNestedWordProblem.RelativeSurfaceMaps.BuildPhysicalAtlas

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.Cylinders
open WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance

private theorem live_and_cyclic {G U : Type} [Group G] {r : Rooted U} (A : MullerSchupp.GroupTree.Action G U r)
    (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (ints : ∀ e : Edge r, Nonempty (Multiplicative ℤ ≃* Rim (a := A) e)) :
    LiveEdges A ∧ CyclicEdges A := by
  constructor
  · intro x y ed
    obtain ⟨f⟩ := ints ⟨x,y,ed⟩
    let z : Multiplicative ℤ := Multiplicative.ofAdd 1
    let u := f z
    have ne : u.val ≠ 1 := by
      intro unit
      have eq : u = 1 := Subtype.ext unit
      exact (by decide : (1 : ℤ) ≠ 0) (f.injective (eq.trans f.map_one.symm))
    exact ⟨u.val,(WNPlane.MapDirections.infinite_iff _).mpr (fun h => ne (tf _ h)),
      u.property.1,u.property.2⟩
  · intro e
    obtain ⟨f⟩ := ints e
    refine ⟨f (Multiplicative.ofAdd 1),fun g => ?_⟩
    refine ⟨(f.symm g).toAdd,?_⟩
    rw [←map_zpow]
    have eq : Multiplicative.ofAdd (1 : ℤ) ^ (f.symm g).toAdd = f.symm g := by
      change Multiplicative.ofAdd ((f.symm g).toAdd • (1 : ℤ)) = f.symm g
      simp only [zsmul_eq_mul,mul_one,Int.cast_id]; rfl
    exact (congrArg f eq).trans (f.apply_symm_apply g)

variable {G V T : Type} [Group G] {t : Rooted V} {a : MullerSchupp.GroupTree.Action G V t} {ev : T → G}
variable (d : Domain a) (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, MullerSchupp.GroupTree.Action (Fix a (d.point q)) (W q) (s q)) (P : Attachment d W s b)
variable (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1})

include P m wp in
/-- A cyclic relative replacement with finite quotient in each local
tree gives an actual pruned cylinder tree with finite quotient.
The atlas uses the geometric center stabilizers and their actual
incident edges. Strict refinement holds for the selected vertex. -/
theorem assembled_cylinder_step
    (baseNo : NoInversion a) (localNo : ∀ q, NoInversion (b q))
    (baseLeafless : ∀ v, ¬ Pruning.Terminal t v)
    (localLeafless : ∀ q, Subsingleton (W q) ∨ ∀ w, ¬ Pruning.Terminal (s q) w)
    (baseV : FiniteOrbits a) (baseE : FiniteEdgeOrbits a)
    (localV : ∀ q, FiniteOrbits (b q)) (localE : ∀ q, FiniteEdgeOrbits (b q))
    (baseCyclic : ∀ e : Edge t, Nonempty (Multiplicative ℤ ≃* Rim (a := a) e))
    (localCyclic : ∀ q (e : Edge (s q)), Nonempty (Multiplicative ℤ ≃* Rim (a := b q) e))
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (centralizers : ∀ g : G, g ≠ 1 → IsCyclic (Subgroup.centralizer ({g} : Set G)))
    (v : V) (split : ¬ ∃ u : W (orbitOf a v),
      ∀ h : Fix a v, (b (orbitOf a v)).act (toHome d v h) u = u) :
    ∃ (U : Type) (r : Rooted U) (a' : MullerSchupp.GroupTree.Action G U r) (A : Atlas a'),
      (∀ x, ¬ Pruning.Terminal r x) ∧
      A.DistinctCenters ∧
      (∀ o : A.Old, ¬ IsMulCommutative (Fix a' (A.domain.point o.val))) ∧
      (∀ c : A.Center, Nonempty (Ports A.domain c.val)) ∧
      (∀ c : A.Center, degree A c = 1 → Proper A c) ∧
      edgeSupport a ⊆ edgeSupport a' ∧
      (∀ H, Refinement.Elliptic a' H → Refinement.Elliptic a H) ∧
      (∀ H, Refinement.Elliptic a' H ↔ Refinement.Elliptic (refinedAction d W s b P) H) ∧
      ¬ Refinement.Elliptic a' (Fix a v) := by
  have fv := finite_refined_vertices d W s b P baseV localV
  have fe := finite_refined_edges d W s b P baseV baseE localE
  obtain ⟨live,cyclic⟩ := live_and_cyclic (refinedAction d W s b P) tf
    (refined_infinite_cyclic d W s b P baseCyclic localCyclic)
  obtain ⟨point,branch,preserve,narrow,lost,leafless⟩ :=
    strict_cylinder_step d W s b P live cyclic m wp baseNo localNo baseLeafless localLeafless
      fe tf centralizers v split
  obtain ⟨atlas,distinct,noncyclic,ports,proper⟩ := physical_atlas live cyclic m wp point branch tf fv fe
  have no := refined_no_inversion d W s b P baseNo localNo
  have leaf := refined_leafless d W s b P baseLeafless localLeafless
  have same := core_elliptic_iff live cyclic m wp point branch no tf fe leaf
  exact ⟨_,_,_,atlas,leafless,distinct,noncyclic,ports,proper,preserve,narrow,same,lost⟩

#print axioms assembled_cylinder_step
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
