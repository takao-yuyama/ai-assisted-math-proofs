import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedIntersectionCover

/-! Short-transport control makes the graph induced on the image
of a carrier equal to the image of its own developed graph. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section
variable {G L V : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem lift_induced_orbit_edge
    (isometric : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (A : Set (sites X o))
    (safe : ∀ g : G, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤1 → g • A=A)
    {x y : sites X o} (hx : x∈A) (hy : y∈A) :
    let z := vertex (V := sites X o) G
    ((developedGraph X o).map z).Adj (z x) (z y) →
      ∃ v∈A, z v=z y ∧ (developedGraph X o).Adj x v := by
  let z := vertex (V := sites X o) G
  change ((developedGraph X o).map z).Adj (z x) (z y) →
    ∃ v∈A, z v=z y ∧ (developedGraph X o).Adj x v
  intro edge
  obtain ⟨_,a,b,ab,readA,readB⟩ := (SimpleGraph.map_adj' z _ _ _).mp edge
  obtain ⟨g,moveA⟩ := Quotient.exact readA.symm
  obtain ⟨h,moveB⟩ := Quotient.exact readB.symm
  change g • a=x at moveA
  change h • b=y at moveB
  let k := g*h⁻¹
  let v := k • y
  have same : v=g • b := by rw [show v=g • (h⁻¹ • y) from mul_smul ..,←moveB,inv_smul_smul]
  have lifted : (metric X o).d x v=1 := by
    calc
      _ = (metric X o).d (g • a) (g • b) := by rw [same,moveA]
      _ = (metric X o).d a b := isometric g _ _
      _ = 1 := ab
  have fixed := safe k x hx y hy lifted.le
  refine ⟨v,?_,vertex_smul k y,lifted⟩
  exact (congrArg (fun S : Set (sites X o) => v∈S) fixed).mp (Set.smul_mem_smul_set hy)

theorem adj_of_quotient_near_carriers
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (A B T U V' : Set (sites X o)) (R : ℕ)
    (stable : ∀ g : G, ∀ x∈T, g • x∈T)
    (near : ∀ x∈T, ∃ (g : G) (a : sites X o), (a∈A ∨ a∈B) ∧
      (metric X o).d x (g • a)≤R)
    (keepA : ∀ x∈T, (∃ a∈A, (metric X o).d x a≤R+1) → x∈U)
    (keepB : ∀ x∈T, (∃ a∈B, (metric X o).d x a≤R+1) → x∈V')
    {x y : sites X o} (hx : x∈T) (hy : y∈T) (adj : (developedGraph X o).Adj x y) :
    let z := vertex (V := sites X o) G
    (z x∈z '' U ∧ z y∈z '' U) ∨ (z x∈z '' V' ∧ z y∈z '' V') := by
  let z := vertex (V := sites X o) G
  obtain ⟨g,a,where_,close⟩ := near x hx
  let D := metric X o
  change D.d x (g • a)≤R at close
  have edge : D.d y x=1 := (D.symm _ _).trans adj
  have tri := D.triangle y x (g • a)
  have first : D.d (g⁻¹ • x) a≤R+1 := by
    have read := iso g⁻¹ x (g • a)
    rw [inv_smul_smul] at read
    change D.d _ _=D.d _ _ at read
    omega
  have second : D.d (g⁻¹ • y) a≤R+1 := by
    have read := iso g⁻¹ y (g • a)
    rw [inv_smul_smul] at read
    change D.d _ _=D.d _ _ at read
    omega
  change (z x∈z '' U ∧ z y∈z '' U) ∨ (z x∈z '' V' ∧ z y∈z '' V')
  rcases where_ with ha|hb
  · exact .inl ⟨⟨_,keepA _ (stable _ _ hx) ⟨a,ha,first⟩,vertex_smul g⁻¹ x⟩,
      ⟨_,keepA _ (stable _ _ hy) ⟨a,ha,second⟩,vertex_smul g⁻¹ y⟩⟩
  · exact .inr ⟨⟨_,keepB _ (stable _ _ hx) ⟨a,hb,first⟩,vertex_smul g⁻¹ x⟩,
      ⟨_,keepB _ (stable _ _ hy) ⟨a,hb,second⟩,vertex_smul g⁻¹ y⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.lift_induced_orbit_edge
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.adj_of_quotient_near_carriers
