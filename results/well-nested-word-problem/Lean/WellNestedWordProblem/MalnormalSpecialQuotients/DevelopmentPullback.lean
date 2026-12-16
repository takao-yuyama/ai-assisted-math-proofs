import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners

/-! Pulling back along an isometry preserves the constants in a
four-point bound and in coarse intersections of carriers. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {A B : Type} {D : Distance A} {F : Distance B}
variable (f : A → B) (isometric : ∀ x y,D.d x y = F.d (f x) (f y))

include isometric in
theorem four_point_pullback {C : ℕ} (hyp : Rips.FourPoint F C) :
    Rips.FourPoint D C := by
  intro p y x o
  simp only [isometric]
  exact hyp (f p) (f y) (f x) (f o)

include isometric in
theorem overlap_pullback {U V : Set B} {C M : ℕ} (bound : OverlapBound F U V C M) :
    OverlapBound D (f ⁻¹' U) (f ⁻¹' V) C M := by
  have near {Y : Set B} {x : A} (h : x ∈ Superconvex.neighborhood D (f ⁻¹' Y) C) :
      f x ∈ Superconvex.neighborhood F Y C := by
    obtain ⟨z,in_Y,close⟩ := h
    exact ⟨f z,in_Y,by simpa only [isometric] using close⟩
  intro x hx y hy
  rw [isometric]
  exact bound (f x) ⟨near hx.1,near hx.2⟩ (f y) ⟨near hy.1,near hy.2⟩

include isometric in
theorem contains_lines_pullback {U : Set B} (inside : ContainsLines F U) :
    ContainsLines D (f ⁻¹' U) := by
  rintro a ⟨R,near⟩ i
  let b : Line F := {
    atIndex := fun k => f (a.atIndex k)
    isometric := fun k l h => (isometric _ _).symm.trans (a.isometric k l h) }
  have hit (k : ℤ) : b.atIndex k ∈ Superconvex.neighborhood F U R := by
    obtain ⟨x,mem,bound⟩ := near k
    exact ⟨f x,mem,by simpa only [isometric] using bound⟩
  exact inside b ⟨R,hit⟩ i

end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.four_point_pullback
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.overlap_pullback
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.contains_lines_pullback
