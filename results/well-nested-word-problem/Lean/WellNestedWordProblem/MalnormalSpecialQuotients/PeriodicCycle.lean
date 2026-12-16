import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.ModEq

/-! A simple cycle has a periodic two-sided traversal with no
immediate reversal, including at the junction of two copies. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CycleTrace
open SimpleGraph
variable {V:Type} {Γ:SimpleGraph V} {u:V}
def atStep (w:Γ.Walk u u) (i:Nat):V:=w.getVert (i%w.length)

theorem period (w:Γ.Walk u u) (i:Nat):atStep w (i+w.length)=atStep w i:=by simp [atStep]
theorem initial (w:Γ.Walk u u):atStep w 0=u:=by simp [atStep]
theorem follows (w:Γ.Walk u u) (loop:w.IsCycle) (i:Nat):Γ.Adj (atStep w i) (atStep w (i+1)):=by
  let k:=w.length
  have len:3≤k:=loop.three_le_length
  let j:=i%k
  have jr:j<k:=Nat.mod_lt _ (by omega)
  have edge:=w.adj_getVert_succ (i:=j) jr
  have idx:(i+1)%k=(j+1)%k:=(Nat.mod_add_mod _ _ _).symm
  change Γ.Adj (w.getVert j) (w.getVert ((i+1)%k))
  rw [idx]
  by_cases h:j+1=k
  · rw [h,Nat.mod_self,w.getVert_zero]
    rwa [h,w.getVert_length] at edge
  · rw [Nat.mod_eq_of_lt (by omega)];exact edge

theorem different (w:Γ.Walk u u) (loop:w.IsCycle) (i:Nat):atStep w i≠atStep w (i+2):=by
  let k:=w.length
  have len:3≤k:=loop.three_le_length
  have h0:i%k<k:=Nat.mod_lt _ (by omega)
  have h2:(i+2)%k<k:=Nat.mod_lt _ (by omega)
  intro eq
  have eq':i%k=(i+2)%k:=loop.getVert_injOn' (by change i%k≤k-1;omega) (by change (i+2)%k≤k-1;omega) eq
  have eqmod:Nat.ModEq k (i+2) (i+0):=eq'.symm
  have dvd:k∣2:=Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' i eqmod)
  have :=Nat.le_of_dvd (show 0<2 by decide) dvd
  omega

#print axioms different
end WellNestedWordProblem.MalnormalSpecialQuotients.CycleTrace

