import WellNestedWordProblem.MalnormalSpecialQuotients.BasedPhysicalIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.ExactSubfamilyOrbitIntersections

/-! Connected intersections through an embedded core are exact,
and convexity recovers their connectivity from exactness. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem relative_orbit_intersection_is_physical
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (separate : ∀ (x : sites X o) (g : G), (metric X o).d x (g • x)≤2 → g • x=x)
    (C : Set (sites X o)) (B : I→Set (sites X o))
    (b : sites X o) (bC : b∈C) (bB : ∀ i, b∈B i)
    (safeC : ∀ (g : G), ∀ x∈C, ∀ y∈C, (metric X o).d x (g • y)≤1 → g • C=C)
    (safeB : ∀ i (g : G), ∀ x∈B i, ∀ y∈B i, (metric X o).d x (g • y)≤1 → g • B i=B i) :
    let z := vertex (V := sites X o) G
    (((developedGraph X o).map z).induce (z '' C∩⋂ i, z '' B i)).Preconnected →
      z '' C∩(⋂ i, z '' B i)=z '' (C∩⋂ i, B i) := by
  let z := vertex (V := sites X o) G
  let A : Option I→Set (sites X o) := fun i => i.elim C B
  have starts : ∀ i, b∈A i := by
    intro i
    cases i
    · exact bC
    · exact bB _
  have safety : ∀ i (g : G), ∀ x∈A i, ∀ y∈A i, (metric X o).d x (g • y)≤1 → g • A i=A i := by
    intro i
    cases i
    · exact safeC
    · exact safeB _
  have all {P : Type} (f : Set (sites X o)→Set P) :
      (⋂ i, f (A i))=f C∩⋂ i, f (B i) := by
    ext x
    constructor
    · intro h
      exact ⟨Set.mem_iInter.mp h none,Set.mem_iInter.mpr (fun i => Set.mem_iInter.mp h (some i))⟩
    · rintro ⟨hC,hB⟩
      apply Set.mem_iInter.mpr
      intro i
      cases i
      · exact hC
      · exact Set.mem_iInter.mp hB _
  have thm := connected_based_orbit_intersection_is_physical X o iso separate A b starts safety
  change (((developedGraph X o).map z).induce (⋂ i, z '' A i)).Preconnected →
    (⋂ i, z '' A i)=z '' (⋂ i, A i) at thm
  have physical : (⋂ i, A i)=C∩⋂ i, B i := all id
  rw [all (z '' ·),physical] at thm
  exact thm

theorem connected_relative_subfamily_of_exact
    (C : Set (sites X o)) (B : I→Set (sites X o))
    (cvC : Convex (metric X o) C) (cvB : ∀ i, Convex (metric X o) (B i))
    (J : Set I) :
    let z := vertex (V := sites X o) G
    z '' C∩(⋂ j : J, z '' B j.val)=z '' (C∩carrierIntersection B J) →
      (((developedGraph X o).map z).induce (z '' C∩⋂ j : J, z '' B j.val)).Preconnected := by
  let z := vertex (V := sites X o) G
  change z '' C∩(⋂ j : J, z '' B j.val)=z '' (C∩carrierIntersection B J) →
    (((developedGraph X o).map z).induce (z '' C∩⋂ j : J, z '' B j.val)).Preconnected
  intro eq
  rw [eq]
  refine projected_induced_preconnected z (convex_developed_graph_connected X o _ ?_)
  intro x hx y hy m bt
  exact ⟨cvC x hx.1 y hy.1 m bt,Set.mem_iInter.mpr (fun j => cvB j.val x
    (Set.mem_iInter.mp hx.2 j) y (Set.mem_iInter.mp hy.2 j) m bt)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.relative_orbit_intersection_is_physical
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.connected_relative_subfamily_of_exact
