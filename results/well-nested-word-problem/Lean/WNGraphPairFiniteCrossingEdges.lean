import WNGraphPairNoIsolatedCrossing
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.GroupAction.Basic

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function
variable {E B:Type} [DecidableEq B] (b:B→Bool)

def EqualEnds (x a:FreeGroup B):Prop:=
  ∃M,∀j:ℕ,M≤j → firstSide b (x*a^j)=firstSide b (x*a⁻¹^j)

theorem norm_ball [Finite B] (n:ℕ):{x:FreeGroup B|FreeGroup.norm x≤n}.Finite:=by
  exact (List.finite_length_le (Direction B) n).preimage (show Injective (@FreeGroup.toWord B _) from
    fun x y h=>by simpa only [FreeGroup.mk_toWord] using congrArg FreeGroup.mk h).injOn

theorem grow (x a:FreeGroup B) (ne:a≠1) (j:ℕ):j≤FreeGroup.norm x+FreeGroup.norm (x*a^j):=by
  have h:=FreeGroup.norm_mul_le x⁻¹ (x*a^j)
  exact (power_length ne j).trans (by simpa using h)

theorem tracking (x a c:FreeGroup B) (ne:a≠1):
    ∃M,∀j:ℕ,M≤j → firstSide b (x*a^j*c)=firstSide b (x*a^j):=by
  refine ⟨FreeGroup.norm x+FreeGroup.norm c+1,?_⟩
  intro j bound
  have h:=grow x a ne j
  simp only [firstSide,head_after (x*a^j) c (by omega)]

theorem conjugate_ends (x a:FreeGroup B):EqualEnds b 1 (x*a*x⁻¹) ↔ EqualEnds b x a:=by
  by_cases ne:a=1
  · subst a;simp [EqualEnds]
  obtain ⟨N,positive⟩:=tracking b x a x⁻¹ ne
  obtain ⟨M,negative⟩:=tracking b x a⁻¹ x⁻¹ (inv_ne_one.mpr ne)
  have transfer (j:ℕ) (large:max N M≤j):
      firstSide b (1*(x*a*x⁻¹)^j)=firstSide b (x*a^j) ∧
      firstSide b (1*(x*a*x⁻¹)⁻¹^j)=firstSide b (x*a⁻¹^j):=by
    constructor
    · simpa only [one_mul,conj_pow] using positive j (le_trans (Nat.le_max_left ..) large)
    · rw [show (x*a*x⁻¹)⁻¹=x*a⁻¹*x⁻¹ by group,conj_pow,one_mul]
      exact negative j (le_trans (Nat.le_max_right ..) large)
  constructor <;> rintro ⟨K,eq⟩ <;> refine ⟨max K (max N M),fun j hj=>?_⟩
  · obtain ⟨p,m⟩:=transfer j (by omega)
    exact p.symm.trans ((eq j (by omega)).trans m)
  · obtain ⟨p,m⟩:=transfer j (by omega)
    exact p.trans ((eq j (by omega)).trans m.symm)

theorem meets_ball {x a:FreeGroup B} (crossing:¬EqualEnds b x a):
    ∃k:ℤ,FreeGroup.norm (x*a^k)≤FreeGroup.norm a:=by
  by_contra! far
  apply crossing
  have pos (j:ℕ):firstSide b (x*a^j)=firstSide b x:=by
    induction j with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ,←mul_assoc]
      have below:FreeGroup.norm a<FreeGroup.norm (x*a^n):=by simpa using far (n:ℤ)
      simpa only [firstSide,head_after _ _ below] using ih
  have neg (j:ℕ):firstSide b (x*a⁻¹^j)=firstSide b x:=by
    induction j with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ,←mul_assoc]
      have below:FreeGroup.norm a⁻¹<FreeGroup.norm (x*a⁻¹^n):=by simpa [zpow_neg,inv_pow] using far (-(n:ℤ))
      simpa only [firstSide,head_after _ _ below] using ih
  exact ⟨0,fun j _=>(pos j).trans (neg j).symm⟩

/-- For an orbit of edges whose stabilizer contains a, the translates
whose peripheral lines cross a specified free-product cut form a
finite set of actual edges. -/
theorem finite_edges [Finite B] {X:Type} [MulAction (FreeGroup B) X] (o:X) (a:FreeGroup B)
    (fixes:a•o=o):{u:X|∃x:FreeGroup B,x•o=u ∧ ¬EqualEnds b x a}.Finite:=by
  apply ((norm_ball (B:=B) (FreeGroup.norm a)).image (fun g:FreeGroup B=>g•o)).subset
  rintro u ⟨x,rfl,hx⟩
  obtain ⟨k,hk⟩:=meets_ball b hx
  have ax:a∈MulAction.stabilizer (FreeGroup B) o:=fixes
  have keep:a^k•o=o:=(MulAction.stabilizer (FreeGroup B) o).zpow_mem ax k
  exact ⟨x*a^k,hk,by change (x*a^k)•o=x•o;rw [mul_smul,keep]⟩

theorem pulls_back [Finite B] [Finite E] [DecidableEq E] (f:FreeGroup E→*FreeGroup B)
    (inj:Injective f) (g:FreeGroup B):∃N,∀x,N≤FreeGroup.norm x → ∀d:Direction E,
      firstSide b (g*f (x*letter d))=firstSide b (g*f x):=by
  classical
  let _ : Fintype E:=Fintype.ofFinite E
  let J:=Finset.univ.sup (fun d:Direction E=>FreeGroup.norm (f (letter d)))
  let S:={x:FreeGroup E|FreeGroup.norm (g*f x)≤J}
  have finite:S.Finite:=(norm_ball (B:=B) J).preimage (show Injective (fun x:FreeGroup E=>g*f x) from
    fun _ _ h=>inj (mul_left_cancel h)).injOn
  refine ⟨finite.toFinset.sup FreeGroup.norm+1,?_⟩
  intro x large d
  have away:J<FreeGroup.norm (g*f x):=by
    by_contra! near
    have mem:x∈finite.toFinset:=finite.mem_toFinset.mpr near
    have bound:=Finset.le_sup (f:=FreeGroup.norm) mem
    omega
  have bound:FreeGroup.norm (f (letter d))≤J:=Finset.le_sup (f:=fun d:Direction E=>FreeGroup.norm (f (letter d))) (Finset.mem_univ _)
  simp only [map_mul,←mul_assoc,firstSide,head_after _ _ (lt_of_le_of_lt bound away)]

#print axioms finite_edges
#print axioms pulls_back
#print axioms conjugate_ends
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
