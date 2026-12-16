import WNExchangeIndependentField
import WNExchangeBaseline
import Mathlib.Data.Fin.Tuple.Basic

/-! Iterated list sampling agrees exactly with the finite product law in
any complete list of pairwise distinct coordinates. -/
namespace WellNestedWordProblem.Exchange.TraverseLaws
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.IndependentField
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]

theorem cons_mean {n : Nat} (p : Fin (n+1)→Law X) (f : (Fin (n+1)→X)→ℝ) :
    (pi p).avg f=(p 0).avg (fun x => (pi (fun j => p j.succ)).avg (fun xs => f (Fin.cons x xs))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  let q := (p 0).prod (pi (fun i : Fin n => p i.succ))
  have same (z : X×(Fin n→X)) : q.atom z=(pi p).atom (e z) := by
    simp [q,pi,Law.prod,e,Fin.consEquiv,Fin.prod_univ_succ]
  change _=(p 0).avg (fun x => (pi (fun i : Fin n => p i.succ)).avg (fun xs => (fun z => f (e z)) (x,xs)))
  rw [←avg_prod (p 0) (pi (fun i : Fin n => p i.succ)) (fun z => f (e z))]
  change (∑z,(pi p).atom z*f z)=∑t,q.atom t*f (e t)
  symm
  exact Fintype.sum_equiv e _ _ (fun t => by rw [same])

theorem traversal (n : Nat) (p : Fin n→Law X) (f : List X→ℝ) :
    sample (List.ofFn p) f=(pi p).avg (fun x => f (List.ofFn x)) := by
  induction n generalizing f with
  | zero => simp [sample,pi,Law.avg,mean]
  | succ n ih =>
    rw [List.ofFn_succ,cons_mean]
    change (p 0).avg _ = (p 0).avg _
    congr 1; funext x
    rw [ih]; congr 1; funext xs; simp [List.ofFn_succ]

noncomputable def enumeration (ks : List J) (nd : ks.Nodup) (covers : ∀j,j∈ks) : Fin ks.length≃J :=
  Equiv.ofBijective ks.get ⟨(fun a b h => Fin.ext ((nd.idxOf_getElem a a.isLt).symm.trans ((congrArg (ks.idxOf ·) h).trans (nd.idxOf_getElem b b.isLt)))),fun j => List.mem_iff_get.mp (covers j)⟩

theorem traverse (ks : List J) (nd : ks.Nodup) (covers : ∀j,j∈ks) (p : J→Law X) (f : List X→ℝ) :
    sample (ks.map p) f=(pi p).avg (fun z => f (ks.map z)) := by
  let key := enumeration ks nd covers
  let E : (J→X) ≃ (Fin ks.length→X) := Equiv.arrowCongr key.symm (.refl X)
  have transform {U : Type} (a : J→U) : List.ofFn (fun i => a (key i))=ks.map a := by
    have ef : List.ofFn (fun i => key i)=ks := List.ofFn_getElem
    simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map a) ef
  rw [←transform p,traversal]
  symm
  apply Fintype.sum_equiv E
  intro z
  have wt : (pi p).atom z=(pi (fun i => p (key i))).atom (E z) := (Fintype.prod_equiv key.symm _ _ (fun j => by simp [E,Equiv.arrowCongr,key])).symm.symm
  rw [wt]
  change _ = _ * f (List.ofFn (fun i => z (key i)))
  rw [transform]

#print axioms traverse
end WellNestedWordProblem.Exchange.TraverseLaws
