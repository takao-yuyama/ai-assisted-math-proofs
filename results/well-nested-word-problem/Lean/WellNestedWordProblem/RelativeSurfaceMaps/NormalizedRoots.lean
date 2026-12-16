import WellNestedWordProblem.RelativeSurfaceMaps.CyclicTracks
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
open FreeGroup
variable {X:Type} [DecidableEq X]
def cyclicWord (x:FreeGroup X):=reduceCyclically x.toWord
def conjugator (x:FreeGroup X):=FreeGroup.mk (reduceCyclically.conjugator x.toWord)
theorem normalized (x:FreeGroup X):x=conjugator x*FreeGroup.mk (cyclicWord x)*(conjugator x)⁻¹:=by
  have h:=congrArg FreeGroup.mk (reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
  simpa only [cyclicWord,conjugator,←FreeGroup.mul_mk,←FreeGroup.inv_mk,FreeGroup.mk_toWord] using h.symm
theorem positive_word (x:FreeGroup X) (live:x≠1):0<(cyclicWord x).length:=by
  by_contra! he
  have emp:cyclicWord x=[]:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
  have h:=normalized x
  rw [emp] at h
  exact live (by simpa [show FreeGroup.mk ([]:List (X×Bool))=1 from rfl] using h)
theorem cyclically_reduced (x:FreeGroup X):IsCyclicallyReduced (cyclicWord x):=
  reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord

theorem power_norm (x:FreeGroup X) (n:ℕ):
    FreeGroup.norm (x^(n+1))=2*(reduceCyclically.conjugator x.toWord).length+(n+1)*(cyclicWord x).length:=by
  rw [FreeGroup.norm,FreeGroup.toWord_pow,reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
  simp [cyclicWord,FreeGroup.invRev,two_mul];omega

theorem conjugate_norm_bound (g x:FreeGroup X):
    FreeGroup.norm (g*x*g⁻¹)≤2*FreeGroup.norm g+FreeGroup.norm x:=by
  have a:=FreeGroup.norm_mul_le (g*x) g⁻¹
  have b:=FreeGroup.norm_mul_le g x
  rw [FreeGroup.norm_inv_eq] at a;omega

private theorem cyclic_le (x y s:FreeGroup X) (h:y=MulAut.conj s x):(cyclicWord y).length≤(cyclicWord x).length:=by
  let n:=2*((reduceCyclically.conjugator x.toWord).length+FreeGroup.norm s)
  have p:y^(n+1)=s*x^(n+1)*s⁻¹:=by rw [h,←map_pow];rfl
  have bound:=conjugate_norm_bound s (x^(n+1))
  rw [←p,power_norm,power_norm] at bound
  by_contra! more
  have gap:(n+1)*((cyclicWord x).length+1)≤(n+1)*(cyclicWord y).length:=Nat.mul_le_mul_left _ more
  rw [Nat.mul_add,Nat.mul_one] at gap
  dsimp [n] at gap bound
  omega

/-- The period bound only uses the conjugacy classes of the cyclic
generators. Cyclic rotation, inversion and a choice of based
representatives all leave it unchanged. -/
theorem length_conjugate (x y s:FreeGroup X) (h:y=MulAut.conj s x):
    (cyclicWord y).length=(cyclicWord x).length:=by
  apply le_antisymm (cyclic_le x y s h)
  apply cyclic_le y x s⁻¹
  rw [h];simp [MulAut.conj_apply];group

theorem length_inverse (x:FreeGroup X):(cyclicWord x⁻¹).length=(cyclicWord x).length:=by
  have norm (n:ℕ):FreeGroup.norm (x⁻¹^(n+1))=FreeGroup.norm (x^(n+1)):=by simp [inv_pow,FreeGroup.norm_inv_eq]
  have one:=norm 0;have two:=norm 1
  rw [power_norm,power_norm] at one two
  omega
#print axioms length_conjugate
#print axioms length_inverse
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
