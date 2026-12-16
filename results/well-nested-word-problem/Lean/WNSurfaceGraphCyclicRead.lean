import WNSurfaceGraphCyclePowers
import WNSurfaceGraphBoundaryFusion
import Mathlib.Logic.Equiv.Fin.Rotate
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open Function WellNestedWordProblem.SurfaceGraph.Polygon Fin.NatCast
variable {T H:Type} [Group H]

theorem rotate_iter (n:ℕ) [NeZero n] (k:ℕ) (i:Fin n) : (finRotate n)^[k] i=i+(k:Fin n) := by
  induction k with
  | zero=>simp
  | succ k ih=>rw [iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]

theorem rotate_closed (n:ℕ) [NeZero n] (k:ℕ) (i:Fin n) : (finRotate n)^[k] i=i ↔ n∣k := by
  rw [rotate_iter,←Fin.natCast_eq_zero (a:=k) (n:=n),add_eq_left]

theorem read_rotate (n:ℕ) [NeZero n] (f:Fin n→H) (i:Fin n) : Conjugate (read (finRotate n) f i n) (List.ofFn f).prod := by
  let s:=finRotate n
  have start : read s f 0 n=(List.ofFn f).prod := by
    rw [←read_product]
    congr 2; funext j
    exact congrArg f (by simp [s,rotate_iter])
  have arrive:s^[i.val] 0=i := by simp [s,rotate_iter]
  have loop:s^[n] 0=0 := (rotate_closed n n 0).mpr dvd_rfl
  have eq:read s f 0 i.val*read s f i n=read s f 0 n*read s f 0 i.val := by
    simpa only [arrive,loop,Nat.add_comm] using
      (read_append s f 0 i.val n).symm.trans ((congrArg (read s f 0) (Nat.add_comm _ _)).trans (read_append s f 0 n i.val))
  refine ⟨(read s f 0 i.val)⁻¹,?_⟩
  rw [←start]; have h:=congrArg (fun z=>(read s f 0 i.val)⁻¹*z) eq; simpa [mul_assoc] using h

theorem unwind (s:Equiv.Perm T) (f:T→H) (t:T) (n:ℕ) :
    read s.symm (fun z=>(f (s.symm z))⁻¹) (s^[n] t) n=(read s f t n)⁻¹ := by
  induction n with
  | zero=>simp [read]
  | succ n ih=>
    rw [iterate_succ_apply',read,Equiv.symm_apply_apply,ih]
    have snoc:=read_append s f t n 1
    simpa only [read,mul_one,mul_inv_rev] using (congrArg Inv.inv snoc).symm

theorem read_reverse (n:ℕ) [NeZero n] (f:Fin n→H) (i:Fin n) :
    Conjugate (read (finRotate n).symm (fun z=>(f ((finRotate n).symm z))⁻¹) i n) ((List.ofFn f).prod)⁻¹ := by
  have h:=unwind (finRotate n) f i n
  rw [(rotate_closed n n i).mpr dvd_rfl] at h
  obtain ⟨u,eq⟩:=read_rotate n f i
  rw [h,eq]; exact ⟨u,by group⟩

#print axioms read_reverse
end WellNestedWordProblem.SurfaceGraph.Ribbon
