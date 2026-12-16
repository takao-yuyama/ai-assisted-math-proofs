import WNSurfaceGraphReturnFiber
import WNSurfaceGraphTargetLoops
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open Function
variable {A T:Type} (s:Equiv.Perm A) (v:Equiv.Perm T) (name:A→T) (projects:Semiconj name s v)
variable (p:T) (n:ℕ) (closes:(v^n) p=p)
theorem lap_power (k:ℕ) (q:Stations name p) :
    ((lap s v name projects p n closes)^[k] q).val=s^[n*k] q.val := by
  have project:Semiconj Subtype.val (lap s v name projects p n closes) (s^n:Equiv.Perm A):=fun _=>rfl
  have eq:=project.iterate_right k q
  rw [(s^n).iterate_eq_pow,←pow_mul,←s.iterate_eq_pow] at eq
  exact eq

theorem return_closes [Finite A] (c:Cycles (lap s v name projects p n closes).symm) :
    let r:=lap s v name projects p n closes
    s^[n*clock r.symm c] (base r.symm c).val=(base r.symm c).val := by
  let r:=lap s v name projects p n closes
  have closed:r^[clock r.symm c] (base r.symm c)=base r.symm c :=
    (fixed_reverse r _ _).mp iterate_minimalPeriod
  exact (lap_power s v name projects p n closes _ _).symm.trans (congrArg Subtype.val closed)

theorem read_repetitions {H:Type} [Group H] (v:Equiv.Perm T) (labels:T→H) (p:T) (n:ℕ)
    (closed:(v^n) p=p) (k:ℕ) : read v labels p (n*k)=(read v labels p n)^k := by
  induction k with
  | zero=>simp [read]
  | succ k ih=>
    rw [Nat.mul_succ,Nat.add_comm,read_append,v.iterate_eq_pow,closed,ih,pow_succ']

#print axioms return_closes
end WellNestedWordProblem.SurfaceGraph.Ribbon
