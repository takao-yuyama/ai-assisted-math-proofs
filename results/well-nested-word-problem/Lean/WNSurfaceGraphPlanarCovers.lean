import WNSurfaceGraphBoundaryDegrees
import WNSurfaceGraphReflections
import WNSurfaceGraphRootOrders
import WNPlaneRowProducts
namespace WellNestedWordProblem.SurfaceGraph.Degree
variable {A F:Type} [Group A] [Field F]

def polygon (n:ℕ) : Cycle (Fin (n+3)) where
  next := finRotate _
  moves := by
    intro i eq
    have bad : (1:Fin (n+3))=0 := add_left_cancel (show i+1=i+0 by simpa using eq)
    have h := congrArg Fin.val bad; simp at h
  apart := by
    intro i eq
    have e : i+1+1=i := by simpa using eq
    have add : i+(1+1)=i+0 := (add_assoc _ _ _).symm.trans (e.trans (add_zero i).symm)
    have bad := add_left_cancel add
    have h := congrArg Fin.val bad
    change 2%(n+3)=0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    contradiction

theorem cycle_rel (n:ℕ) (z:Fin (n+3)→F) : edges (pair (polygon n) z)=1 := by
  let a := refl (polygon n) z
  have invol (i) : a i*a i=1 := Equiv.ext (change_twice (polygon n) z i)
  exact WNPlane.RowProducts.rotate_identity a a (by simp [invol])

def planarFrame (g n:ℕ) (z:Fin (n+3)→F) : Data g (n+3) (Equiv.Perm (Fin (n+3)→F)) where
  handle := fun _=>(1,1)
  boundary := pair (polygon n) z
  rel := by rw [cycle_rel]; simp [letters,WellNestedWordProblem.SurfaceOrientation.clashes,WellNestedWordProblem.SurfaceOrientation.cross,Function.comp_def]

theorem planar_cover (m:Model A g (b+3)) (d:Fin (b+3)→ℕ) (safe:∀i,2<d i) :
    ∃N:Subgroup A,N.Normal ∧ N.FiniteIndex ∧
      ∀i (a:A) (n:ℕ),a*(m.generators.boundary i)^n*a⁻¹∈N ↔ d i∣n := by
  obtain ⟨p,hp,_,dvd⟩ := common_prime d (fun i=>by have := safe i; omega)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨units,orders⟩ := roots_of_orders p d dvd
  let z := fun i=>(units i : ZMod p)
  let dta := planarFrame g b z
  let φ : A→*Equiv.Perm (Fin (b+3)→ZMod p) := m.param.symm dta
  have eval (i) : φ (m.generators.boundary i)=pair (polygon b) z i := by
    rw [←sound_boundary,show m.param φ=dta from m.param.apply_symm_apply _]; rfl
  refine ⟨φ.ker,inferInstance,inferInstance,?_⟩
  intro i a n
  change φ _=1 ↔ _
  rw [map_mul,map_mul,map_inv,map_pow,eval]
  have conj_iff (x y:Equiv.Perm (Fin (b+3)→ZMod p)) : x*y*x⁻¹=1 ↔ y=1 := by
    constructor
    · intro h; have e := congrArg (fun t=>x⁻¹*t*x) h; simpa [mul_assoc] using e
    · rintro rfl; simp
  rw [conj_iff,exact_period (polygon b) z i (units i).ne_zero (unequal_inverse _ (by rw [orders]; exact safe i))]
  exact (coe_period (units i) n).trans (by rw [orders])

#print axioms planar_cover
end WellNestedWordProblem.SurfaceGraph.Degree
