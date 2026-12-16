import WNSurfaceGraphRibbonCycles
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open Function
variable {A V:Type} (s:Equiv.Perm A) (d:Equiv.Perm V) (v:A→V)
theorem zpow_intertwine (cov:∀i,v (s i)=d (v i)) (n:ℤ) (i:A) :
    v ((s^n) i)=(d^n) (v i) := by
  have forward (k:ℕ) (x:A) : v ((s^k) x)=(d^k) (v x) := by
    simpa only [←s.iterate_eq_pow,←d.iterate_eq_pow] using (show Semiconj v s d from cov).iterate_right k x
  cases n with
  | ofNat k=>exact forward k i
  | negSucc k=>
    simp only [zpow_negSucc]
    apply (d^(k+1)).injective
    have eq:=forward (k+1) ((s^(k+1)).symm i)
    change (d^(k+1)) (v ((s^(k+1)).symm i))=(d^(k+1)) ((d^(k+1)).symm (v i))
    simpa only [Equiv.apply_symm_apply] using eq.symm

theorem orbit_detection [Finite A] (inj:Function.Injective v) (cov:∀i,v (s i)=d (v i))
    (i j:Cycles s) (n:ℤ) (eq:(d^n) (v (base s i))=v (base s j)) :
    i=j ∧ (clock s j:ℤ)∣n := by
  have moved:(s^n) (base s i)=base s j:=inj ((zpow_intertwine s d v cov n _).trans eq)
  have same:i=j:=(class_base s i).symm.trans ((Quotient.sound (show s.SameCycle _ _ from ⟨n,moved⟩)).trans (class_base s j))
  obtain rfl:=same
  exact ⟨rfl,(MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a:=s) (b:=base s i) (n:=n)).mp moved⟩

#print axioms orbit_detection
end WellNestedWordProblem.SurfaceGraph.Ribbon
