import WNPathPolynomialFamilies
import Mathlib.Algebra.Group.Conj

/-! Moving constants to the right in an interpolated blue component.
Normalization is at the actual identity tuple of the parameter groups.
The remaining factor is a word in conjugates of coordinate homomorphisms. -/
namespace WellNestedWordProblem.PathCoefficients.Families
variable {J H G L : Type} [Group G] [Group L]

def conjugated (X : J→H→G) : Subgroup (H→G) :=
  Subgroup.closure (Set.range (fun q : G×J => fun h => q.1*X q.2 h*q.1⁻¹))

theorem conjugated_stable (X : J→H→G) (c : G) {v : H→G} (ok : v∈conjugated X) :
    (fun h => c*v h*c⁻¹)∈conjugated X := by
  induction ok using Subgroup.closure_induction with
  | mem v mem =>
    obtain ⟨⟨d,j⟩,rfl⟩ := mem
    apply Subgroup.subset_closure
    exact ⟨(c*d,j),funext (fun h => by simp [mul_assoc])⟩
  | one =>
    simp only [Pi.one_apply,one_mul,mul_one,mul_inv_cancel,inv_one]; exact (conjugated X).one_mem
  | mul u v hu hv ih jh =>
    convert (conjugated X).mul_mem ih jh using 1
    ext h; simp [mul_assoc]
  | inv v hv ih =>
    convert (conjugated X).inv_mem ih using 1
    ext h; simp [mul_assoc]

theorem normalize_at (X : J→H→G) (o : H) (zero : ∀j,X j o=1) {v : H→G} (win : v∈algebra X) :
    (fun h => v h*(v o)⁻¹)∈conjugated X := by
  induction win using Subgroup.closure_induction with
  | mem f inF =>
    rcases inF with ⟨j,rfl⟩|⟨c,rfl⟩
    · apply Subgroup.subset_closure
      exact ⟨(1,j),funext (fun h => by simp [zero])⟩
    · simp only [Pi.one_apply,one_mul,mul_one,mul_inv_cancel,inv_one]; exact (conjugated X).one_mem
  | one => simp only [Pi.one_apply,one_mul,mul_one,mul_inv_cancel,inv_one]; exact (conjugated X).one_mem
  | mul u v hu hv ih jh =>
    convert (conjugated X).mul_mem ih (conjugated_stable X (u o) jh) using 1
    ext h; simp [mul_assoc]
  | inv v hv ih =>
    convert conjugated_stable X (v o)⁻¹ ((conjugated X).inv_mem ih) using 1
    ext h; simp [mul_assoc]

theorem lift_blue (X : J→H→G) (o : H) (zero : ∀j,X j o=1) (eval : L→*(H→G))
    (lift : ∀c j,∃w : L,eval w=fun h => c*X j h*c⁻¹) {v : H→G} (poly : v∈algebra X) :
    ∃W : L,∀h,v h=eval W h*v o := by
  have sub : conjugated X≤eval.range := (Subgroup.closure_le _).mpr (by rintro _ ⟨⟨c,j⟩,rfl⟩; exact lift c j)
  obtain ⟨W,eq⟩ := sub (normalize_at X o zero poly)
  exact ⟨W,fun h => by rw [congrFun eq h]; simp⟩

#print axioms normalize_at
#print axioms lift_blue
end WellNestedWordProblem.PathCoefficients.Families
