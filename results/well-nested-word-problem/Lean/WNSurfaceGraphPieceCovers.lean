import WNSurfaceGraphPlanarCovers
import WNSurfaceGraphAnnulusWeights
namespace WellNestedWordProblem.SurfaceGraph.Degree
open WellNestedWordProblem.SurfaceOrientation
variable {A:Type} [Group A]

def annulusRim (d:ℕ) : Fin 2→Multiplicative (ZMod d) := fun i=>if i=0 then Multiplicative.ofAdd 1 else (Multiplicative.ofAdd 1)⁻¹

def annulusFrame (d:ℕ) : Data 0 2 (Multiplicative (ZMod d)) where
  handle := Fin.elim0
  boundary := annulusRim d
  rel := by simp [letters,edges,clashes,annulusRim,List.ofFn_succ]

theorem annulus_cover (m:Model A 0 2) (d:ℕ) (pos:0<d) :
    ∃N:Subgroup A,N.Normal ∧ N.FiniteIndex ∧
      ∀i (a:A) (n:ℕ),a*(m.generators.boundary i)^n*a⁻¹∈N ↔ d∣n := by
  let _ : NeZero d := ⟨pos.ne'⟩
  let φ : A→*Multiplicative (ZMod d) := m.param.symm (annulusFrame d)
  have eval (i) : φ (m.generators.boundary i)=annulusRim d i := by rw [←sound_boundary,show m.param φ=_ from m.param.apply_symm_apply _]; rfl
  refine ⟨φ.ker,inferInstance,inferInstance,?_⟩
  intro i a n
  change φ _=1 ↔ _
  rw [map_mul,map_mul,map_pow,map_inv,eval]
  simp only [mul_comm (φ a),mul_inv_cancel_right]
  have primary : (Multiplicative.ofAdd (1:ZMod d))^n=1 ↔ d∣n := by
    change Multiplicative.ofAdd (n • (1:ZMod d))=Multiplicative.ofAdd 0 ↔ _
    simp [ZMod.natCast_eq_zero_iff]
  by_cases e:i=0 <;> simpa [annulusRim,e] using primary

theorem cover_piece (m:Model A g b) (euler:2≤2*g+b) (d:Fin b→ℕ) (high:∀i,2<d i)
    (ann:g=0→b=2→∀i j,d i=d j) :
    ∃N:Subgroup A,N.Normal ∧ N.FiniteIndex ∧
      ∀i (a:A) (n:ℕ),a*(m.generators.boundary i)^n*a⁻¹∈N ↔ d i∣n := by
  cases g with
  | succ g => exact cover m d (fun i=>by have := high i; omega)
  | zero =>
    have cuts:2≤b := by simpa using euler
    cases b with | zero=>omega | succ b=>
      cases b with | zero=>omega | succ b=>
        cases b with
        | zero =>
          obtain ⟨N,normal,finite,all⟩ := annulus_cover m (d 0) (by have := high 0; omega)
          exact ⟨N,normal,finite,fun i a n=>by rw [ann rfl rfl i 0]; exact all i a n⟩
        | succ b => exact planar_cover m d high

theorem annulus_pair (m:Model A 0 2) (i j:Fin 2) : Ratio.Same (m.generators.boundary i) (m.generators.boundary j) := by
  have rel := m.generators.rel
  have eq : m.generators.boundary 0*m.generators.boundary 1=1 := by simpa [letters,edges,clashes,List.ofFn_succ] using rel
  have inv := eq_inv_of_mul_eq_one_left eq
  fin_cases i <;> fin_cases j
  · exact Or.inl (IsConj.refl _)
  · exact Or.inr (inv ▸ IsConj.refl _)
  · apply Ratio.Same.symm; exact Or.inr (inv ▸ IsConj.refl _)
  · exact Or.inl (IsConj.refl _)

#print axioms cover_piece
end WellNestedWordProblem.SurfaceGraph.Degree
