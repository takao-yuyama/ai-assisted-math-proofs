import WellNestedWordProblem.CubicalGeometry.PrimeBoundaryCovers
import WellNestedWordProblem.CubicalGeometry.TorsionQuotients

/-! Only the finite images of the original cell stabilizers need to
be retained through a finite quotient of the intermediate group. -/

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup

variable {G A : Type} [GroupLaw G] [Group A] {seeds : List (Set G)}

/-- Separating the prime-order elements of the finite cell images
gives a finite-index normal subgroup of the original group. Its
kernel contains no nonidentity torsion if the intermediate kernel
contains none. -/
theorem torsionfree_cover_of_prime_cell_images (L : LocalFamily seeds) (π : G →* A)
    (finiteImages : ∀ i : L.cells, Finite ((stabilizer i.val).map π))
    (torsionfree : ∀ g ∈ π.ker, IsOfFinOrder g → g = 1)
    (separate : ∀ (i : L.cells) a, a ∈ (stabilizer i.val).map π → (orderOf a).Prime →
      ∃ M : FiniteIndexNormalSubgroup A, a ∉ M) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ g ∈ N, IsOfFinOrder g → g = 1 := by
  classical
  obtain ⟨N,cellKernel⟩ := WellNestedWordProblem.CubicalGeometry.Gluing.finite_image_restrictions_of_prime_order
    (fun i : L.cells => stabilizer i.val) π finiteImages separate
  refine ⟨N,fun g member tor => ?_⟩
  by_contra live
  obtain ⟨i,x,a,read,outside⟩ := L.torsion g live tor
  have inside : a ∈ N.toSubgroup.comap (stabilizer i.val).subtype := by
    change a.val ∈ N.toSubgroup
    rw [read]
    exact N.isNormal'.conj_mem g member x
  rw [cellKernel i] at inside
  have aTor : IsOfFinOrder a.val := by
    obtain ⟨n,pos,period⟩ := tor.exists_pow_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n,pos,?_⟩
    rw [read,conj_pow,period,mul_one,mul_inv_cancel]
  have eq : a.val = 1 := torsionfree a.val inside aTor
  have killed : (MulAut.conj x) g = 1 := read.symm.trans eq
  exact live ((MulAut.conj x).injective (killed.trans (map_one (MulAut.conj x)).symm))

end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.torsionfree_cover_of_prime_cell_images
