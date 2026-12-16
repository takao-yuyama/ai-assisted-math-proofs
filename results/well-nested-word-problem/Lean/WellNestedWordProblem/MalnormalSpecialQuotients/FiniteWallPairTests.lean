import WellNestedWordProblem.CubicalGeometry.WallPairSeparability

/-! A wall-pair property can be read in a finite normal cover
on every pair in finitely many diagonal orbits. Examples are
equality and transversality among incident cooriented walls. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.MalnormalSpecialQuotients
open scoped Pointwise

variable {G W I : Type} [Group G] [MulAction G W] [Finite I]

theorem finite_cover_preserves_pair_test (ports : I → W × W)
    (P : W × W → Prop) (stable : ∀ g : G, ∀ b, P (g • b) ↔ P b)
    (given : FiniteIndexNormalSubgroup G)
    (sep : ∀ i, SubsetSeparable
      ((MulAction.stabilizer G (ports i).1 : Set G) * (MulAction.stabilizer G (ports i).2 : Set G))) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup ≤ given.toSubgroup ∧
      ∀ i j (g h : G), SamePairOver N.toSubgroup (g • ports i) (h • ports j) → (P (ports i) ↔ P (ports j)) := by
  let positives := {i : I // P (ports i)}
  let negatives := {j : I // ¬ P (ports j)}
  let pos (i : positives) := ports i.val
  let neg (j : negatives) := ports j.val
  have distinct (i : positives) (j : negatives) :
      ¬ ∃ g : G, g • (pos i).1 = (neg j).1 ∧ g • (pos i).2 = (neg j).2 := by
    rintro ⟨g,l,r⟩
    have eq : g • pos i = neg j := Prod.ext l r
    have true_at : P (g • pos i) := (stable g (pos i)).mpr i.property
    rw [eq] at true_at
    exact j.property true_at
  obtain ⟨N,low,reject⟩ := finite_cover_separates_pair_orbit_banks pos neg given distinct (fun i => sep i.val)
  refine ⟨N,low,?_⟩
  have swap {u v : W × W} (f : SamePairOver N.toSubgroup u v) : SamePairOver N.toSubgroup v u := by
    obtain ⟨g,⟨k,hk,readsK⟩,⟨l,hl,readsL⟩⟩ := f
    refine ⟨g⁻¹,⟨g⁻¹*k⁻¹*g,?_,?_⟩,⟨g⁻¹*l⁻¹*g,?_,?_⟩⟩
    · simpa only [inv_inv] using N.isNormal'.conj_mem k⁻¹ (N.toSubgroup.inv_mem hk) g⁻¹
    · have eq : (g⁻¹*k⁻¹*g)*g⁻¹ = (k*g)⁻¹ := by group
      rw [eq,←readsK,inv_smul_smul]
    · simpa only [inv_inv] using N.isNormal'.conj_mem l⁻¹ (N.toSubgroup.inv_mem hl) g⁻¹
    · have eq : (g⁻¹*l⁻¹*g)*g⁻¹ = (l*g)⁻¹ := by group
      rw [eq,←readsL,inv_smul_smul]
  intro i j g h same
  constructor
  · intro yes
    by_contra no
    exact reject ⟨i,yes⟩ ⟨j,no⟩ g h same
  · intro yes
    by_contra no
    exact reject ⟨j,yes⟩ ⟨i,no⟩ h g (swap same)

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.finite_cover_preserves_pair_test
