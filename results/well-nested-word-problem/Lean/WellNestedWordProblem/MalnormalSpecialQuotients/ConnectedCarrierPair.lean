import WellNestedWordProblem.MalnormalSpecialQuotients.BasedPhysicalIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.GateRetractOrbitImages

/-! Pair forms of the results on intersections with a convex
core and on based connected intersections. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section
variable {G L V : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem carrier_pair_connection_through_core
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C U B : Set (sites X o)) (inside : C⊆U) (occupied : C.Nonempty)
    (cvC : Convex (metric X o) C) (cvU : Convex (metric X o) U) (cvB : Convex (metric X o) B)
    (hit : ∀ g : G, (U∩g • B).Nonempty → (C∩g • B).Nonempty) :
    let z := vertex (V := sites X o) G
    let Y := SimpleGraph.map z (developedGraph X o)
    (Y.induce (z '' C∩z '' B)).Preconnected → (Y.induce (z '' U∩z '' B)).Preconnected := by
  have thm := quotient_intersection_connected_via_convex_core X o iso C U inside occupied cvC cvU
    (fun _ : Unit => B) (fun _ => cvB) (fun _ => hit)
  dsimp only at thm ⊢
  have constant : (⋂ _ : Unit, vertex (V := sites X o) G '' B)=vertex (V := sites X o) G '' B := by
    ext x
    exact ⟨fun h => Set.mem_iInter.mp h (),fun h => Set.mem_iInter.mpr (fun _ => h)⟩
  rwa [constant] at thm

theorem carrier_pair_connection_retracts_to_core
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C U B : Set (sites X o)) (inside : C⊆U) (occupied : C.Nonempty) (cvC : Convex (metric X o) C)
    (safe : ∀ g : G, ∀ x∈U, ∀ y∈U, (metric X o).d x (g • y)≤1 → g • C=C)
    (cvB : Convex (metric X o) B) (hit : ∀ g : G, (U∩g • B).Nonempty → (C∩g • B).Nonempty) :
    let z := vertex (V := sites X o) G
    let Y := SimpleGraph.map z (developedGraph X o)
    (Y.induce (z '' U∩z '' B)).Preconnected → (Y.induce (z '' C∩z '' B)).Preconnected := by
  have thm := core_intersection_connected_of_connected_thickening X o iso C U inside occupied cvC safe
    (fun _ : Unit => B) (fun _ => cvB) (fun _ => hit)
  dsimp only at thm ⊢
  have constant : (⋂ _ : Unit, vertex (V := sites X o) G '' B)=vertex (V := sites X o) G '' B := by
    ext x
    exact ⟨fun h => Set.mem_iInter.mp h (),fun h => Set.mem_iInter.mpr (fun _ => h)⟩
  rwa [constant] at thm

theorem connected_based_carrier_pair_intersection_is_physical
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (separate : ∀ (x : sites X o) (g : G), (metric X o).d x (g • x)≤2 → g • x=x)
    (A B : Set (sites X o)) (base : (A∩B).Nonempty)
    (safeA : ∀ g : G, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A)
    (safeB : ∀ g : G, ∀ x∈B, ∀ y∈B, (metric X o).d x (g • y)≤1 → g • B=B) :
    let z := vertex (V := sites X o) G
    (((developedGraph X o).map z).induce (z '' A∩z '' B)).Preconnected →
      z '' A∩z '' B=z '' (A∩B) := by
  let z := vertex (V := sites X o) G
  let S : Bool→Set (sites X o) := fun b => if b then B else A
  obtain ⟨b,hb⟩ := base
  have starts : ∀ i, b∈S i := by
    intro i
    cases i
    · exact hb.1
    · exact hb.2
  have safety : ∀ i (g : G), ∀ x∈S i, ∀ y∈S i, (metric X o).d x (g • y)≤1 → g • S i=S i := by
    intro i
    cases i
    · exact safeA
    · exact safeB
  have all : (⋂ i, S i)=A∩B := by
    ext x
    refine ⟨fun hx => ⟨Set.mem_iInter.mp hx false,Set.mem_iInter.mp hx true⟩,?_⟩
    rintro ⟨ha,hb⟩
    apply Set.mem_iInter.mpr
    intro i
    cases i
    · exact ha
    · exact hb
  have images : (⋂ i, z '' S i)=z '' A∩z '' B := by
    ext x
    refine ⟨fun hx => ⟨Set.mem_iInter.mp hx false,Set.mem_iInter.mp hx true⟩,?_⟩
    rintro ⟨ha,hb⟩
    apply Set.mem_iInter.mpr
    intro i
    cases i
    · exact ha
    · exact hb
  have thm := connected_based_orbit_intersection_is_physical X o iso separate S b starts safety
  change (((developedGraph X o).map z).induce (⋂ i, z '' S i)).Preconnected →
    (⋂ i, z '' S i)=z '' (⋂ i, S i) at thm
  rwa [all,images] at thm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.connected_based_carrier_pair_intersection_is_physical
