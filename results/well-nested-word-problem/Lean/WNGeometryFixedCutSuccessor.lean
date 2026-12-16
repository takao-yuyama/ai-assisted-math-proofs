import WNGeometryFiniteCutSuccessor

/-! If a finite-cut successor acquires a fixed class, that class
contains every actual cut point of the ordinary boundary. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G} [Infinite G]
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

/-- A fixed class for the coarsened relation contains all singleton
separators. In particular each pair of cut points is separated by only
finitely many classes for the preceding relation. -/
theorem fixed_cut_successor_contains_all_cuts (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ) (R : Setoid Y)
    (equiv : ∀ g x y, R.r x y → R.r (β g x) (β g y))
    (x : Y) (fixed : ∀ t : T, (finiteCutSuccessor R).r x (β (ev t) x)) :
    ∀ z : Y, (¬ IsPreconnected ({z} : Set Y)ᶜ) → (finiteCutSuccessor R).r x z := by
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let S := finiteCutSuccessor R
  have all (g : G) : S.r x (β g x) := by
    obtain ⟨w, rfl⟩ := m.generates g
    induction w with
    | nil =>
      change S.r x (β 1 x)
      simpa only [map_one, Homeomorph.one_apply] using S.refl x
    | cons a w ih =>
      change S.r x (β (ev a * MullerSchupp.GrammarDifferences.read ev w) x)
      rw [map_mul, Homeomorph.mul_apply]
      exact S.trans (fixed a) (finiteCutSuccessor_equivariant R (β (ev a)) (equiv (ev a) _ _) ih)
  have dense := dense_iff_inter_open.mp (dense_orbit_of_global_cut m C hyp ends wp tf p cut x)
  intro z zcut
  obtain ⟨A⟩ := exists_singleton_cut z zcut
  obtain ⟨_, lb, ⟨g, rfl⟩⟩ := dense _ A.rightClosed.isOpen_compl A.leftOnly
  obtain ⟨_, rb, ⟨h, rfl⟩⟩ := dense _ A.leftClosed.isOpen_compl A.rightOnly
  have c := finiteCutSuccessor_convex R
  exact S.trans (all g) (c (S.trans (S.symm (all g)) (all h)) ⟨A, lb, rb⟩)

#print axioms fixed_cut_successor_contains_all_cuts
end WellNestedWordProblem.Geometry.RayBoundary
