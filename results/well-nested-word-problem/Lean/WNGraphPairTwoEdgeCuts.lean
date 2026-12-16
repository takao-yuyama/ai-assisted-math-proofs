import WNGraphPairIrreduciblePieces
import Mathlib.Algebra.BigOperators.Fin
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

abbrev TurnIndex (w:Multiword I E) := Σi:I,Fin (ring (w i)).length
def endpoints (w:Multiword I E) (u:TurnIndex w) : Turn E := (ring (w u.1)).get u.2

theorem indexed_sum [Fintype I] (w:Multiword I E) (f:Turn E→ℕ) :
    (∑u:TurnIndex w,f (endpoints w u))=∑i,mass f (ring (w i)) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  let l:=ring (w i)
  change (∑j:Fin l.length,f (l.get j))=(l.map f).sum
  have tab : List.ofFn (fun j:Fin l.length=>f (l.get j))=l.map f := by
    change List.ofFn (f ∘ l.get)=l.map f
    rw [←List.map_ofFn]; simp
  rw [←tab,List.sum_ofFn]

/-- If deleting one edge and one vertex disconnects a minimal
Whitehead graph, a nonempty side K avoiding the pivot and its inverse
has an edge cut of size at most two. Edges are actual indexed turns,
so parallel edges remain distinct. -/
theorem two_edge_cut [DecidableEq E] [Fintype I] {w:Multiword I E} (min:Minimal w) (a:Direction E)
    (K:Direction E→Bool) (out:K a=false) (op:K (opposite a)=false) (exception:TurnIndex w)
    (apart:∀u:TurnIndex w,u≠exception → (endpoints w u).1≠a → (endpoints w u).2≠a →
      K (endpoints w u).1=K (endpoints w u).2) :
    (Finset.univ.filter (fun u:TurnIndex w=>K (endpoints w u).1≠K (endpoints w u).2)).card≤2 := by
  classical
  let s (d:Direction E):=if d=a then true else K d
  let d (z:Turn E):=incidence a z
  let c (z:Turn E):=crosses s z
  let cut (u:TurnIndex w):=if K (endpoints w u).1=K (endpoints w u).2 then 0 else 1
  let exc (u:TurnIndex w):=if u=exception then 2 else 0
  have bound:(∑u:TurnIndex w,d (endpoints w u))≤∑u:TurnIndex w,c (endpoints w u) := by
    rw [indexed_sum,indexed_sum]
    simpa only [d,c,incidence_mass,edge_mass] using cut_bound min s a (by simp [s]) (by simp [s,opposite_ne,op])
  have per (u:TurnIndex w) : c (endpoints w u)+cut u≤d (endpoints w u)+exc u := by
    let z:=endpoints w u
    have off:=apart u
    change (u≠exception → z.1≠a → z.2≠a → K z.1=K z.2) at off
    change crosses s z+(if K z.1=K z.2 then 0 else 1) ≤ incidence a z+(if u=exception then 2 else 0)
    by_cases l:z.1=a <;> by_cases r:z.2=a
    · simp [crosses,s,incidence,lamp,l,r]
    · cases h:K z.2 <;> simp [crosses,s,incidence,lamp,l,r,out,h]
    · cases h:K z.1 <;> simp [crosses,s,incidence,lamp,l,r,out,h]
    · by_cases hit:u=exception
      · cases h:K z.1 <;> cases k:K z.2 <;> simp [crosses,s,incidence,lamp,l,r,hit,h,k]
      · simp [crosses,s,incidence,lamp,l,r,hit,off hit l r]
  have tot:=Finset.sum_le_sum (s:=Finset.univ) (fun u _=>per u)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at tot
  have two:(∑u:TurnIndex w,exc u)=2 := by simp [exc]
  have card : (∑u:TurnIndex w,cut u)=(Finset.univ.filter (fun u:TurnIndex w=>K (endpoints w u).1≠K (endpoints w u).2)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h:K (endpoints w u).1=K (endpoints w u).2 <;> simp [cut,h]
  omega

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.two_edge_cut
