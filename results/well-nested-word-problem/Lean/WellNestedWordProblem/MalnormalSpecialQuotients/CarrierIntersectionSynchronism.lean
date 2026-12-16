import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedIntersectionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamGeometry

/-! A based intersection can remain connected relative to a smaller
carrier through all further refinements, even after the first
carrier is no longer preserved isomorphically. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section
variable {G W I J : Type} [Group G] [MulAction G W]

theorem based_intersection_synchronism [Finite I] [Finite J]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P Q : Subgroup G) (u : I→W) (v : J→W)
    (sep : SubsetSeparable ((P : Set G)*(Q : Set G)))
    (A : Set W) (base : (A∩orbitBank Q v).Nonempty)
    (movesA : ∀ g∈P, ∀ x∈A, g • x∈A)
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ g∈saturation P N, (orbitBank P u∩g • orbitBank Q v).Nonempty →
        (A∩g • orbitBank Q v).Nonempty := by
  obtain ⟨N,below,factor⟩ := finite_cover_for_based_translates free P Q u v sep given
  refine ⟨N,below,?_⟩
  intro g hg occupied
  obtain ⟨x,hx,y,hy,moved⟩ := occupied
  obtain ⟨a,b,read⟩ := factor g hg x hx y hy moved
  obtain ⟨p,ha,hb⟩ := base
  refine ⟨a.val • p,movesA a.val a.property p ha,?_⟩
  refine ⟨b.val⁻¹ • p,orbit_bank_stable Q v b⁻¹ hb,?_⟩
  change g • (b.val⁻¹ • p)=a.val • p
  rw [←read,mul_smul,smul_inv_smul]

end

namespace ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore

variable {G L V I J : Type} [Group G] [Finite I] [Finite J]
variable {E : L→L→Prop} (X : Local E V) (o : V) [MulAction G (sites X o)]

/-- Any intermediate convex carrier has the same relative
intersection property in all the specified refinements. -/
theorem connected_relative_carrier_intersection
    (isometric : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (free : ∀ (w : sites X o) (g h : G), g • w=h • w → g=h)
    (P Q : Subgroup G) (u : I→sites X o) (v : J→sites X o)
    (sep : SubsetSeparable ((P : Set G)*(Q : Set G)))
    (A : Set (sites X o)) (base : (A∩orbitBank Q v).Nonempty)
    (movesA : ∀ g∈P, ∀ x∈A, g • x∈A)
    (convexB : Convex (metric X o) (orbitBank Q v))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ (Z : Set (sites X o)), A⊆Z → Z⊆orbitBank P u → Convex (metric X o) Z →
        ∀ g∈saturation P N, ∀ x : ↥(Z∩g • orbitBank Q v),
          ∃ y : ↥(Z∩g • orbitBank Q v), y.val∈A ∧
            ((developedGraph X o).induce (Z∩g • orbitBank Q v)).Reachable x y := by
  obtain ⟨N,below,synced⟩ := based_intersection_synchronism free P Q u v sep A base movesA given
  refine ⟨N,below,?_⟩
  intro Z grows within cZ g hg x
  obtain ⟨y,inA,inB⟩ := synced g hg ⟨x.val,within x.property.1,x.property.2⟩
  have cB := CarrierAmalgam.convex_translate_of_isometric isometric convexB g
  have cIntersection : Convex (metric X o) (Z∩g • orbitBank Q v) :=
    fun p hp q hq w onInterval => ⟨cZ p hp.1 q hq.1 w onInterval,cB p hp.2 q hq.2 w onInterval⟩
  let z : ↥(Z∩g • orbitBank Q v) := ⟨y,⟨grows inA,inB⟩⟩
  exact ⟨z,inA,convex_developed_graph_connected X o _ cIntersection x z⟩

end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.based_intersection_synchronism
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.connected_relative_carrier_intersection
