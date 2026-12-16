import WNGraphPairCleanPermutations
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
namespace WellNestedWordProblem.GraphPair.LoopCover
open Function
variable {E T Q:Type} [Group Q] (next:Equiv.Perm T) (dir:T→Direction E)

def signed (mark:E→Q) : Direction E→Q
  | (e,true) => mark e
  | (e,false) => (mark e)⁻¹

def prefixProduct (mark:E→Q) (t:T) : ℕ→Q
  | 0 => 1
  | n+1 => prefixProduct mark t n*signed mark (dir (next^[n] t))

noncomputable abbrev period (next:Equiv.Perm T) (t:T) := minimalPeriod next t

noncomputable def loop (mark:E→Q) (t:T) : Q := prefixProduct next dir mark t (period next t)

theorem projects (mark:E→Q) (proj:Q→*Equiv.Perm T) (step:∀u,((proj (signed mark (dir u)))⁻¹) u=next u)
    (t:T) (n:ℕ) : ((proj (prefixProduct next dir mark t n))⁻¹) t=next^[n] t := by
  induction n with
  | zero => simp [prefixProduct]
  | succ n ih =>
    simp only [prefixProduct,map_mul,mul_inv_rev,Equiv.Perm.mul_apply,ih,step,Function.iterate_succ_apply']

/-- The map records the vertex after j complete traversals and k letters
of the next traversal. Distinct positions in an elevation stay distinct
in every regular cover factoring through the chosen finite cover. -/
theorem clean (mark:E→Q) (proj:Q→*Equiv.Perm T) (step:∀u,((proj (signed mark (dir u)))⁻¹) u=next u)
    (t:T) (g:Q) : Function.Injective (fun p:Fin (orderOf (loop next dir mark t))×Fin (period next t)=>
      g*(loop next dir mark t)^p.1.val*prefixProduct next dir mark t p.2.val) := by
  let a:=loop next dir mark t
  have fix_ (j:Nat) : ((proj (a^j))⁻¹) t=t := by
    have one : ((proj a)⁻¹) t=t := (projects next dir mark proj step t (period next t)).trans iterate_minimalPeriod
    induction j with
    | zero => simp
    | succ j ih => simpa only [pow_succ,map_mul,mul_inv_rev,Equiv.Perm.mul_apply,ih] using one
  rintro ⟨j,k⟩ ⟨j',k'⟩ eq
  have prod:a^j.val*prefixProduct next dir mark t k.val=a^j'.val*prefixProduct next dir mark t k'.val :=
    mul_left_cancel (by simpa only [mul_assoc] using eq)
  have coord:=congrArg (fun h:Q=>(proj h)⁻¹ t) prod
  simp only [map_mul,mul_inv_rev,Equiv.Perm.mul_apply,fix_,projects next dir mark proj step] at coord
  obtain rfl:k=k' := Fin.ext (iterate_injOn_Iio_minimalPeriod k.isLt k'.isLt coord)
  exact Prod.ext (Fin.ext (pow_injOn_Iio_orderOf j.isLt j'.isLt (mul_right_cancel prod))) rfl

/-- A concrete permutation representation of the free group, with
finite image, simultaneously makes all the prescribed immersed cycles
clean in its normal cover. -/
noncomputable def quotientMap [Finite T] (imm:Immersed next dir) : FreeGroup E→*Equiv.Perm T :=
  FreeGroup.lift (fun e=>(permutation next dir imm e)⁻¹)

theorem quotient_follows [Finite T] (imm:Immersed next dir) (t:T) :
    (signed (fun e=>quotientMap next dir imm (FreeGroup.of e)) (dir t))⁻¹ t=next t := by
  have h:=reads next dir imm t
  rcases eq:dir t with ⟨e,b⟩
  rw [eq] at h
  cases b <;> simpa [signed,quotientMap] using h

theorem finite_clean [Finite T] (imm:Immersed next dir) (t:T) (g:Equiv.Perm T) :
    let gen (e:E):=quotientMap next dir imm (FreeGroup.of e)
    Function.Injective (fun p:Fin (orderOf (loop next dir gen t))×Fin (period next t)=>
      g*(loop next dir gen t)^p.1.val*prefixProduct next dir gen t p.2.val) :=
  clean next dir _ (MonoidHom.id _) (quotient_follows next dir imm) t g

end WellNestedWordProblem.GraphPair.LoopCover
#print axioms WellNestedWordProblem.GraphPair.LoopCover.finite_clean
