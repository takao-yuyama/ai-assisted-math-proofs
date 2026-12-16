import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCollarSpacing
import WellNestedWordProblem.MalnormalSpecialQuotients.FramedPrincipalCollars

/-! Isometric charts preserve convexity and the uniform
neighbourhood overlap of the chosen carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {U V : Type} {D : Distance U} {D' : Distance V}
variable (e : U ≃ V) (iso : ∀ x y, D'.d (e x) (e y) = D.d x y)

include iso in
theorem image_convex_in_isometric_chart {A : Set U} (cv : Convex D A) :
    Convex D' (e '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z between
  obtain ⟨x, rfl⟩ := e.surjective z
  rw [iso, iso, iso] at between
  exact ⟨x, cv a ha b hb x between, rfl⟩

include iso in
theorem image_has_overlap_bound_in_isometric_chart {A B : Set U} {r M : ℕ}
    (bound : OverlapBound D A B r M) :
    OverlapBound D' (e '' A) (e '' B) r M := by
  have pull {T : Set U} {x : U} (mem : e x ∈ Superconvex.neighborhood D' (e '' T) r) :
      x ∈ Superconvex.neighborhood D T r := by
    obtain ⟨_, ⟨y, hy, rfl⟩, near⟩ := mem
    exact ⟨y, hy, (iso x y).symm.trans_le near⟩
  intro x hx y hy
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  rw [iso]
  exact bound a ⟨pull hx.1, pull hx.2⟩ b ⟨pull hy.1, pull hy.2⟩

include iso in
theorem four_point_in_isometric_chart {δ : ℕ} (hyp : Rips.FourPoint D δ) :
    Rips.FourPoint D' δ := by
  intro a b c d
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  obtain ⟨d, rfl⟩ := e.surjective d
  simpa only [iso] using hyp a b c d

end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry

variable {G V Q : Type} [Group G] [MulAction G V] [Finite Q]
variable {D : Distance V}

theorem finite_orbit_bank_of_bounded_centers
    (A : Set V) (stable : ∀ (g : G) x, x ∈ A → g • x ∈ A)
    (iso : ∀ (g : G) x y, D.d (g • x) (g • y) = D.d x y)
    (balls : ∀ x r, {y | D.d y x ≤ r}.Finite) (centres : Q → V) (r : ℕ)
    (close : ∀ x ∈ A, ∃ (g : G) (q : Q), D.d x (g • centres q) ≤ r) :
    HasOrbitBank (⊤ : Subgroup G) A := by
  let F (q : Q) := {y : V // y ∈ A ∧ D.d y (centres q) ≤ r}
  let _ (q : Q) : Finite (F q) := (balls (centres q) r).subset (fun _ hy => hy.2)
  refine ⟨Σ q, F q, inferInstance, fun s => s.2.val, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, g, rfl⟩
    exact stable g.val s.2.val s.2.property.1
  · intro x hx
    obtain ⟨g, q, atX⟩ := close x hx
    have read := iso g⁻¹ x (g • centres q)
    rw [inv_smul_smul] at read
    exact ⟨⟨q, g⁻¹ • x, stable g⁻¹ x hx, read.trans_le atX⟩,
      ⟨g, Subgroup.mem_top _⟩, smul_inv_smul g x⟩

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.image_convex_in_isometric_chart
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.image_has_overlap_bound_in_isometric_chart
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.four_point_in_isometric_chart
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_orbit_bank_of_bounded_centers
