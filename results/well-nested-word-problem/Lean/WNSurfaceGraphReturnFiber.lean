import WNSurfaceGraphReturnOrbits
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open Function
variable {A T U:Type} (s:Equiv.Perm A) (v:Equiv.Perm T) (name:A→T) (projects:Semiconj name s v)
variable (p:T) (n:ℕ) (closes:(v^n) p=p)
abbrev Stations := {a:A // name a=p}
noncomputable def lap : Equiv.Perm (Stations name p) :=
  (s^n).subtypeEquiv (fun a=>by
    have equiv_:name ((s^n) a)=(v^n) (name a):=by simpa only [←s.iterate_eq_pow,←v.iterate_eq_pow] using projects.iterate_right n a
    change name a=p ↔ name ((s^n) a)=p
    rw [equiv_]; constructor
    · intro eq; rw [eq]; exact closes
    · intro eq; exact (v^n).injective (eq.trans closes.symm))

theorem lap_val (a:Stations name p) : (lap s v name projects p n closes a).val=s^[n] a.val := by rw [s.iterate_eq_pow]; rfl

/-- Return orbits at a marked vertex of a target circle give disjoint
lifts. Their periods detect all integral powers, in either direction. -/
theorem lap_detects [Finite A] (d:Equiv.Perm U) (sheet:Stations name p→U) (inj:Function.Injective sheet)
    (trace:∀q,d (sheet (lap s v name projects p n closes q))=sheet q)
    (i j:Cycles (lap s v name projects p n closes).symm) (z:ℤ)
    (move:(d^z) (sheet (base _ i))=sheet (base _ j)) :
    i=j ∧ (clock (lap s v name projects p n closes).symm j:ℤ)∣z := by
  apply orbit_detection (lap s v name projects p n closes).symm d sheet inj _ i j z move
  intro u; simpa only [Equiv.apply_symm_apply] using (trace ((lap s v name projects p n closes).symm u)).symm

#print axioms lap_detects
end WellNestedWordProblem.SurfaceGraph.Ribbon
