import WNSurfaceGraphRibbonCycles
namespace WellNestedWordProblem.SurfaceGraph.Ribbon
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier Function
variable {U T H:Type} [Group H]

def read (s:Equiv.Perm T) (f:T→H) (t:T) : ℕ→H
  | 0=>1
  | n+1=>f t*read s f (s t) n

theorem read_append (s:Equiv.Perm T) (f:T→H) (t:T) (n k:ℕ) :
    read s f t (n+k)=read s f t n*read s f (s^[n] t) k := by
  induction n generalizing t with
  | zero=>simp [read]
  | succ n ih=>rw [Nat.succ_add,read,read,ih,mul_assoc,Function.iterate_succ_apply]

theorem read_product (s:Equiv.Perm T) (f:T→H) (t:T) (n:ℕ) :
    (List.ofFn (fun i:Fin n=>f (s^[i.val] t))).prod=read s f t n := by
  induction n generalizing t with
  | zero=>simp [read]
  | succ n ih=>simpa [List.ofFn_succ,Function.iterate_succ_apply,read] using congrArg (fun a=>f t*a) (ih (s t))

theorem read_orbit {X:Type} (s:Equiv.Perm T) (a:T→Lit X) (f:X→H) (c:Cycles s) :
    value f (rows s a c)=read s (fun t=>lit f (a t)) (base s c) (clock s c) := by
  unfold value rows
  rw [List.map_ofFn]; exact read_product s (fun t=>lit f (a t)) (base s c) (clock s c) 

theorem read_periods (s:Equiv.Perm T) (f:T→H) (t:T) (k:ℕ) :
    read s f t (k*minimalPeriod s t)=read s f t (minimalPeriod s t)^k := by
  induction k with
  | zero=>simp [read]
  | succ k ih=>
    have closed: s^[k*minimalPeriod s t] t=t := (isPeriodicPt_minimalPeriod s t).const_mul k
    rw [Nat.succ_mul,read_append,ih,closed,pow_succ]

theorem period_descent [Finite U] [Finite T] (s:Equiv.Perm U) (v:Equiv.Perm T) (proj:U→T)
    (projects:∀t,proj (s t)=v (proj t)) (f:T→H) (c:Cycles s) :
    ∃k:ℕ,0<k ∧ clock s c=k*minimalPeriod v (proj (base s c)) ∧
      read s (f∘proj) (base s c) (clock s c)=
        read v f (proj (base s c)) (minimalPeriod v (proj (base s c)))^k := by
  let z:=base s c
  have h:Function.Semiconj proj s v:=projects
  have closes:IsPeriodicPt v (clock s c) (proj z) := ((h.iterate_right _).eq z).symm.trans (congrArg proj iterate_minimalPeriod)
  obtain ⟨k,length⟩:=closes.minimalPeriod_dvd
  have len:clock s c=k*minimalPeriod v (proj z) := by simpa only [Nat.mul_comm] using length
  have transferred (y:U) (n:ℕ) : read s (f∘proj) y n=read v f (proj y) n := by
    induction n generalizing y with | zero=>rfl | succ n ih=>rw [read,read,ih,projects]; rfl
  refine ⟨k,?_,len,?_⟩
  · by_contra! eq; have := positive s c; simp [show k=0 by omega] at len; omega
  · rw [transferred,len,read_periods]

#print axioms period_descent
end WellNestedWordProblem.SurfaceGraph.Ribbon
