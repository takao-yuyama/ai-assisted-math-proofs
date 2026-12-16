import WNSurfaceGraphGluingModels
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
/-! Finite covers prescribing every boundary degree of a positive-genus
orientable piece independently. Two sheets of an abelian translation
group make the product of the boundary permutations a single commutator. -/
namespace WellNestedWordProblem.SurfaceGraph.Degree
open WellNestedWordProblem.SurfaceOrientation
variable {K A:Type} [CommGroup K] [Group A]

def shift (x y:K) : Equiv.Perm (K⊕K) := Equiv.sumCongr (Equiv.mulLeft x) (Equiv.mulLeft y)
def exchange (K:Type) : Equiv.Perm (K⊕K) := Equiv.sumComm _ _

def diag : K→*Equiv.Perm (K⊕K) where
  toFun x := shift x x⁻¹
  map_one' := by ext w; cases w <;> simp [shift]
  map_mul' := by intro x y; ext w; cases w <;> simp [shift,Equiv.Perm.mul_apply,mul_assoc,mul_left_comm,mul_comm]

theorem faithful : Function.Injective (diag (K:=K)) := by
  intro x y eq
  have e := DFunLike.congr_fun eq (Sum.inl (1:K))
  simpa [diag,shift] using e

theorem cross_shift (z:K) : cross (shift z 1) (exchange K)=diag z := by
  ext w
  cases w <;> simp [cross,shift,exchange,diag,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,mul_assoc] <;> rfl

def frame (g:ℕ) (u:Boundaries b K) : Data (g+1) b (Equiv.Perm (K⊕K)) where
  boundary := diag∘u
  handle := Fin.cons (shift (edges u)⁻¹ 1,exchange K) (fun _=>((1,1):Equiv.Perm (K⊕K)×_))
  rel := by
    rw [←map_edges]
    unfold letters clashes
    rw [List.ofFn_succ]
    have neutral : cross (1:Equiv.Perm (K⊕K)) 1=1 := by simp [cross]
    simp [cross_shift,neutral,Function.comp_def,Fin.cons_zero,Fin.cons_succ]

def finiteMonodromy (m:Model A (g+1) b) (u:Boundaries b K) : A→*Equiv.Perm (K⊕K) := m.param.symm (frame g u)

theorem monodromy_boundary (m:Model A (g+1) b) (u:Boundaries b K) (i:Fin b) :
    finiteMonodromy m u (m.generators.boundary i)=diag (u i) := by
  rw [←sound_boundary,finiteMonodromy,m.param.apply_symm_apply]; rfl

abbrev Deck (d:Fin b→ℕ) := (i:Fin b)→Multiplicative (ZMod (d i))
def direction (d:Fin b→ℕ) (i:Fin b) : Deck d := fun j=>if j=i then Multiplicative.ofAdd 1 else 1

theorem periodic (d:Fin b→ℕ) (i:Fin b) (n:ℕ) : direction d i^n=1 ↔ d i∣n := by
  constructor
  · intro eq
    have e := congrFun eq i
    have z := congrArg Multiplicative.toAdd e
    simpa [direction,ZMod.natCast_eq_zero_iff] using z
  · intro h; funext j
    by_cases e:j=i
    · subst j; apply Multiplicative.toAdd.injective
      simpa [direction,ZMod.natCast_eq_zero_iff] using h
    · simp [direction,e]

theorem cover (m:Model A (g+1) b) (d:Fin b→ℕ) (pos:∀i,0<d i) :
    ∃N:Subgroup A,N.Normal ∧ N.FiniteIndex ∧
      ∀i (a:A) (n:ℕ),a*(m.generators.boundary i)^n*a⁻¹∈N ↔ d i∣n := by
  let φ := finiteMonodromy m (direction d)
  letI (i:Fin b) : NeZero (d i) := ⟨(pos i).ne'⟩
  refine ⟨φ.ker,inferInstance,inferInstance,?_⟩
  intro i a n
  change φ _=1 ↔ _
  rw [map_mul,map_mul,map_inv,map_pow,show φ (m.generators.boundary i)=_ from monodromy_boundary m (direction d) i]
  rw [←map_pow]
  have iff (x y:Equiv.Perm (Deck d⊕Deck d)) : x*y*x⁻¹=1 ↔ y=1 := by
    constructor
    · intro eq; have := congrArg (fun t=>x⁻¹*t*x) eq; simpa [mul_assoc] using this
    · rintro rfl; simp
  rw [iff,←(diag (K:=Deck d)).map_one,faithful.eq_iff,periodic]

#print axioms cover
end WellNestedWordProblem.SurfaceGraph.Degree
