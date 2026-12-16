import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierIncidence
import WellNestedWordProblem.MalnormalSpecialQuotients.PeriodicCycle

/-! The bipartite graph whose edges are the actual nonempty
intersections of the two carrier families is a forest. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore SimpleGraph
variable {V A B:Type} {D:Distance V} {C Q M:Nat}

def incidenceRel (f:A→B→Prop):A⊕B→A⊕B→Prop
  | .inl a,.inr b=>f a b
  | .inr b,.inl a=>f a b
  | _,_=>False

def intersectionGraph (f:A→B→Prop):SimpleGraph (A⊕B) where
  Adj:=incidenceRel f
  symm:=⟨by rintro (a|a) (b|b) <;> exact id⟩
  loopless:=⟨by rintro (a|a) <;> exact id⟩

theorem other_right {f:A→B→Prop} (a:A) {v:A⊕B} (h:(intersectionGraph f).Adj (.inl a) v):∃b,v=.inr b:=by
  cases v with | inl _=>exact False.elim h | inr b=>exact ⟨b,rfl⟩
theorem other_left {f:A→B→Prop} (b:B) {v:A⊕B} (h:(intersectionGraph f).Adj (.inr b) v):∃a,v=.inl a:=by
  cases v with | inl a=>exact ⟨a,rfl⟩ | inr _=>exact False.elim h

variable (data:Arrangement D A B C Q M)
abbrev carrierGraph:=intersectionGraph (fun a b=>meet (data.black a) (data.red b))

theorem incidence_forest (geo:Geodesic D) (hyp:Rips.FourPoint D C):(carrierGraph data).IsAcyclic:=by
  intro v w loop
  let k:=w.length
  have pos:0<k:=by have :=loop.three_le_length;change 0<w.length;omega
  let t:=CycleTrace.atStep w
  have step (i:Nat):(carrierGraph data).Adj (t i) (t (i+1)):=CycleTrace.follows w loop i
  have start:∃shift:Nat,∃a:A,t shift=.inl a:=by
    cases e:t 0 with
    | inl a=>exact ⟨0,a,e⟩
    | inr b=>
      obtain ⟨a,ha⟩:=other_left b (e ▸ step 0)
      exact ⟨1,a,ha⟩
  obtain ⟨shift,start,first⟩:=start
  let f (i:Nat):=t (shift+i)
  have adj (i:Nat):(carrierGraph data).Adj (f i) (f (i+1)):=step _
  have alternate (i:Nat):∃a:A,∃b:B,f (2*i)=.inl a ∧ f (2*i+1)=.inr b:=by
    induction i with
    | zero=>
      have first':f 0=.inl start:=by simpa [f] using first
      obtain ⟨b,eb⟩:=other_right start (first' ▸ adj 0)
      exact ⟨start,b,first',eb⟩
    | succ i ih=>
      obtain ⟨_,b,_,h⟩:=ih
      obtain ⟨a,ha⟩:=other_left b (h ▸ adj (2*i+1))
      have ea:f (2*(i+1))=.inl a:=(show 2*i+1+1=2*(i+1) by omega) ▸ ha
      obtain ⟨b',eb⟩:=other_right a (ea ▸ adj (2*(i+1)))
      exact ⟨a,b',ea,eb⟩
  choose a b e h using alternate
  let bl (i:Fin k):=a i.val
  let red (i:Fin k):=b i.val
  have period (i:Nat):f (i+k)=f i:=by
    change t (shift+(i+k))=t (shift+i)
    rw [←Nat.add_assoc];exact CycleTrace.period w _
  have wrap (i:Fin k) (j:Nat):f (2*(next i).val+j)=f (2*(i.val+1)+j):=by
    by_cases small:i.val+1<k
    · exact congrArg (fun z=>f (2*z+j)) (Nat.mod_eq_of_lt small)
    · have end_:i.val+1=k:=by have :=i.isLt;omega
      change f (2*((i.val+1)%k)+j)=_
      rw [end_,Nat.mod_self,Nat.mul_zero,Nat.zero_add,show 2*k+j=(j+k)+k by omega,period,period]
  have nextA (i:Fin k):f (2*i.val+2)=.inl (bl (next i)):=by
    have w:=wrap i 0
    simp only [Nat.add_zero] at w
    rw [show 2*i.val+2=2*(i.val+1) by omega,←w];exact e _
  have nextB (i:Fin k):f (2*i.val+3)=.inr (red (next i)):=by
    rw [show 2*i.val+3=2*(i.val+1)+1 by omega,←wrap i 1];exact h _
  have diff (i:Nat):f i≠f (i+2):=by
    change t (shift+i)≠t (shift+(i+2));rw [←Nat.add_assoc];exact CycleTrace.different w loop _
  apply no_reduced_circuit data geo hyp k pos bl red
  · intro i;have s:=adj (2*i.val);rw [e _,h _] at s;exact s
  · intro i;have s:=adj (2*i.val+1);rw [h _,show 2*i.val+1+1=2*i.val+2 by omega,nextA] at s;exact s
  · intro i eq
    exact diff _ ((e i.val).trans ((congrArg Sum.inl eq).trans (nextA i).symm))
  · intro i eq
    exact diff _ ((h i.val).trans ((congrArg Sum.inr eq).trans (nextB i).symm))

#print axioms incidence_forest
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

