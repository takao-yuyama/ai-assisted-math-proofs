import WNSurfaceGraphCoverOccurrences
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier Function
variable {T X:Type} [Finite T] (s:Equiv.Perm T)

abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid s)
noncomputable def base (c:Cycles s) : T := c.out
noncomputable def clock (c:Cycles s) := minimalPeriod s (base s c)
def classOf (t:T) : Cycles s := Quotient.mk _ t

theorem class_base (c:Cycles s) : classOf s (base s c)=c := Quotient.out_eq c
theorem positive (c:Cycles s) : 0<clock s c := by
  have fixes : IsPeriodicPt s (orderOf s) (base s c) := by
    change s^[orderOf s] (base s c)=base s c
    rw [s.iterate_eq_pow,pow_orderOf_eq_one]; rfl
  exact fixes.minimalPeriod_pos (orderOf_pos _)

noncomputable def tick (p:(c:Cycles s) × Fin (clock s c)) : T := s^[p.2.val] (base s p.1)

theorem tick_class (p:(c:Cycles s) × Fin (clock s c)) : classOf s (tick s p)=p.1 := by
  rw [←class_base s p.1]
  apply Quotient.sound
  change s.SameCycle (s^[p.2.val] (base s p.1)) (base s p.1)
  rw [s.iterate_eq_pow]
  exact (Equiv.Perm.SameCycle.refl _ _).pow_left

theorem tick_bijective : Function.Bijective (tick s) := by
  constructor
  · rintro ⟨c,i⟩ ⟨d,j⟩ eq
    have h:=congrArg (classOf s) eq; rw [tick_class,tick_class] at h
    change c=d at h; subst d
    have ind : i=j := Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt eq)
    cases ind; rfl
  · intro t
    let c:=classOf s t
    have same : s.SameCycle (base s c) t := Quotient.exact (class_base s c)
    obtain ⟨n,h⟩:=same.exists_nat_pow_eq
    refine ⟨⟨c,⟨n%clock s c,Nat.mod_lt _ (positive s c)⟩⟩,?_⟩
    exact iterate_mod_minimalPeriod_eq.trans (by simpa only [s.iterate_eq_pow] using h)

noncomputable def rows (a:T→Lit X) (c:Cycles s) : Word X := List.ofFn (fun i:Fin (clock s c)=>a (tick s ⟨c,i⟩))

noncomputable def points (a:T→Lit X) : Occ (rows s a) ≃ (c:Cycles s) × Fin (clock s c) :=
  Equiv.sigmaCongrRight (fun c=>finCongr (by simp [rows]))

theorem rows_read (a:T→Lit X) (p:Occ (rows s a)) : letterAt (rows s a) p=a (tick s (points s a p)) := by
  rcases p with ⟨c,i⟩
  change (List.ofFn (fun k:Fin (clock s c)=>a (tick s ⟨c,k⟩)))[i.val]=(a (tick s ⟨c,⟨i.val,by simpa [rows] using i.isLt⟩⟩))
  rw [List.getElem_ofFn]

theorem rows_complete (a:T→Lit X) (once:Function.Bijective a) : Function.Bijective (letterAt (rows s a)) := by
  have h:letterAt (rows s a)=a∘tick s∘points s a := funext (rows_read s a)
  exact h ▸ once.comp ((tick_bijective s).comp (points s a).bijective)

#print axioms rows_complete
end WellNestedWordProblem.SurfaceGraph.Ribbon
