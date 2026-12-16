import WellNestedWordProblem.MalnormalSpecialQuotients.AmalgamConnectedIntersection

/-! The whole convex hull of an amalgam is covered in the quotient
by neighbourhoods of its two based pieces. The same radius tests
control extra identifications and accidental short edges. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section
variable {G W : Type} [Group G] [MulAction G W] {D : Distance W}

theorem no_short_move_in_carrier_neighborhood
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A : Set W) (R S K : ℕ) (size : 2*R+S≤K)
    (safe : NoShortCarrierMove D G A K) {g : G} {x y : W}
    (nx : ∃ a∈A, D.d x a≤R) (ny : ∃ b∈A, D.d y b≤R) (short : D.d x (g • y)≤S) :
    g∈MulAction.stabilizer G A := by
  obtain ⟨a,ha,first⟩ := nx
  obtain ⟨b,hb,last⟩ := ny
  have start : D.d a x≤R := (D.symm a x).le.trans first
  have finish : D.d (g • y) (g • b)≤R := (isometric g y b).le.trans last
  have total := D.triangle a x (g • b)
  have middle := D.triangle x (g • y) (g • b)
  exact safe g a ha b hb (by omega)

/-- The orbit image of the full hull is covered by the images of
the two based thickenings. -/
theorem quotient_covered_by_near_pieces
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A B T U V : Set W) (R : ℕ)
    (near : ∀ x∈T, ∃ y∈⋃ t : Node (G := G) A B, carrier A B t, D.d x y≤R)
    (stable : ∀ g : G, ∀ x∈T, g • x∈T)
    (keepA : ∀ x∈T, (∃ y∈A, D.d x y≤R) → x∈U) (insideA : U⊆T)
    (keepB : ∀ x∈T, (∃ y∈B, D.d x y≤R) → x∈V) (insideB : V⊆T) :
    let z := vertex (V := W) G
    z '' T = z '' U ∪ z '' V := by
  let z := vertex (V := W) G
  refine Set.Subset.antisymm ?_ (by
    rintro b (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨x,insideA hx,rfl⟩
    · exact ⟨x,insideB hx,rfl⟩)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,close⟩ := near x hx
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hy
  have local_ (R₀ : Set W) (g : G) (at_ : y∈g • R₀) :
      ∃ a∈R₀, D.d (g⁻¹ • x) a≤R := by
    obtain ⟨a,ha,rfl⟩ := at_
    have metric := isometric g⁻¹ x (g • a)
    rw [inv_smul_smul] at metric
    exact ⟨a,ha,metric.le.trans close⟩
  rcases every_node A B t with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact Or.inl ⟨g⁻¹ • x,keepA _ (stable _ _ hx) (local_ A g ht),vertex_smul g⁻¹ x⟩
  · exact Or.inr ⟨g⁻¹ • x,keepB _ (stable _ _ hx) (local_ B g ht),vertex_smul g⁻¹ x⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.quotient_covered_by_near_pieces
