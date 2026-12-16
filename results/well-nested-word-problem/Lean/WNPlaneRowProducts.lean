import WNPlaneBlueEvaluation
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Rotate a red-before-blue identity at the end of the first red
component. Prefix products include both the empty and the complete
partialProduct, so the last-to-first edge uses the same circular convention. -/
namespace WNPlane.RowProducts
variable {H K : Type} [Group H] [Group K] {r:ℕ}

def partialProduct (v:Fin r→H) (n:ℕ) := ((List.ofFn v).take n).prod

@[simp] theorem zero (v:Fin r→H) : partialProduct v 0=1 := by simp [partialProduct]
@[simp] theorem full (v:Fin r→H) : partialProduct v r=(List.ofFn v).prod := by
  unfold partialProduct
  rw [List.take_of_length_le (by simp)]

theorem succ (v:Fin r→H) (i:Fin r) : partialProduct v (i.val+1)=partialProduct v i.val*v i := by
  unfold partialProduct
  rw [List.take_succ_eq_append_getElem (by simp)]
  simp

theorem map_prefix (f:H→*K) (v:Fin r→H) (n:ℕ) : f (partialProduct v n)=partialProduct (fun i => f (v i)) n := by
  simp [partialProduct,map_list_prod,List.map_take,List.map_ofFn,Function.comp_def]

omit [Group H] in
theorem of_range (f:ℕ→H) (n:ℕ) : (List.range n).map f=List.ofFn (fun i:Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

theorem next_prefix (v:Fin r→H) (loop:(List.ofFn v).prod=1) (i:Fin r) :
    partialProduct v i.val*v i=partialProduct v (finRotate r i).val := by
  rw [←succ]
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases last:i=Fin.last n
    · subst i
      rw [finRotate_last]
      change partialProduct v (n+1)=partialProduct v 0
      rw [full,zero,loop]
    · rw [coe_finRotate_of_ne_last last]

private def after {n:ℕ} (u:Fin (n+1)→H) (i:ℕ) := if h:i<n+1 then u ⟨i,h⟩ else u 0

omit [Group H] in
private theorem after_next {n:ℕ} (u:Fin (n+1)→H) (i:Fin (n+1)) :
    after u (i.val+1)=u (finRotate _ i) := by
  by_cases last:i=Fin.last n
  · subst i; simp [after]
  · have hi : i.val<n := Fin.val_lt_last last
    simp only [after,dite_eq_left (show i.val+1<n+1 by omega)]
    exact congrArg u (Fin.ext (coe_finRotate_of_ne_last last).symm)

theorem rotate_identity (u v:Fin r→H) (loop:(List.ofFn (fun i => u i*v i)).prod=1) :
    (List.ofFn (fun i => v i*u (finRotate r i))).prod=1 := by
  cases r with
  | zero => simp
  | succ r =>
    let red := fun i => u i*v i
    let blue := fun i => v i*u (finRotate _ i)
    have eq (n:ℕ) (hn:n≤r+1) : u 0*partialProduct blue n=partialProduct red n*after u n := by
      induction n with
      | zero => simp [after]
      | succ n ih =>
        let i:Fin (r+1) := ⟨n,by omega⟩
        have succB := succ blue i
        have succR := succ red i
        change partialProduct blue (n+1)=partialProduct blue n*blue i at succB
        change partialProduct red (n+1)=partialProduct red n*red i at succR
        rw [succB,succR,←mul_assoc,ih (by omega)]
        have curr : after u n=u i := dite_eq_left i.isLt
        rw [curr,show after u (n+1)=u (finRotate _ i) from after_next u i]
        simp [blue,red,mul_assoc]
    have E := eq (r+1) le_rfl
    rw [full,full,show (List.ofFn red).prod=1 from loop] at E
    have E' : u 0*(List.ofFn blue).prod=u 0 := by simpa [after] using E
    exact mul_left_cancel (E'.trans (mul_one _).symm)

#print axioms rotate_identity
end WNPlane.RowProducts
