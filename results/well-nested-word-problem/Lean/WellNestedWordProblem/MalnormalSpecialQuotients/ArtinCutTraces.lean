import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCoverWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCutLocal
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallGeodesics

/-! Actual finite hyperplanes crossed by signed paths, with
the physical source of each crossing recorded upstairs. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
variable {L V Q:Type} {E:L→L→Prop} (X:Local E V)

inductive Traces:V→Word L→V→List (Hyperplane X)→Prop
| nil (x):Traces x [] x []
| cons {x y z:V} (d:L×Bool) {w hs} (edge:step X d.2 d.1 x y):Traces y w z hs→
    Traces x (d::w) z (crossed X d.2 d.1 x y edge::hs)

theorem trace_exists {x y:V} {w:Word L} (p:Reads X x w y):∃hs,Traces X x w y hs:=by
  induction p with
  | nil=>exact ⟨[],.nil _⟩
  | cons d edge _ ih=>obtain ⟨hs,z⟩:=ih;exact ⟨_,.cons _ edge z⟩

theorem reads_cut (C:Set (Hyperplane X)) {x y:V} {w:Word L} {hs} (p:Traces X x w y hs) (miss:∀h∈hs,h∉C):
    Reads (cut X C) x w y:=by
  induction p with
  | nil=>exact .nil _
  | cons d e _ ih=>
    obtain ⟨a,s⟩:=d
    have h:=miss _ List.mem_cons_self
    have t:=ih (fun k hk=>miss k (List.mem_cons_of_mem _ hk))
    cases s <;>exact .cons _ ⟨e,h⟩ t

variable [Group Q] (π:Artin E→*Q)
def Witness (h:Hyperplane (finiteCover X π)) (a:L) (g:Artin E):Prop:=
  ∃x y:V,∃e:(finiteCover X π).edge a (x,π g) (y,π (g*gen E a)),wall (finiteCover X π) a e=h

theorem crossing_witness (g:Artin E) (s:Bool) (a:L) {p q:V×Q} (start:p.2=π g) (e:step (finiteCover X π) s a p q):
    Witness X π (crossed (finiteCover X π) s a p q e) a (origin E a g s) ∧ q.2=π (g*letter E (a,s)):=by
  obtain ⟨u,z⟩:=p;obtain ⟨v,t⟩:=q
  change z=π g at start;subst z
  cases s with
  | true=>
    have e':t=π (g*gen E a):=by simpa only [map_mul] using edge_value X π a e
    subst t
    exact ⟨⟨u,v,e,rfl⟩,rfl⟩
  | false=>
    have e':π g=t*π (gen E a):=edge_value X π a e
    have et:t=π (g*(gen E a)⁻¹):=by rw [map_mul,map_inv,e',mul_inv_cancel_right]
    subst t
    refine ⟨?_,rfl⟩
    change Witness X π (wall (finiteCover X π) a e) a (g*(gen E a)⁻¹)
    refine ⟨v,u,?_,?_⟩
    · rw [inv_mul_cancel_right];exact e
    · simp only [inv_mul_cancel_right]

theorem find_crossing (g:Artin E) {x y:V×Q} (start:x.2=π g) {w hs} (walk:Traces (finiteCover X π) x w y hs)
    (h:Hyperplane (finiteCover X π)) (mem:h∈hs):
    ∃(p q:Word L) (s:Bool),let a:=DoubleDot.color (finiteCover X π) h
      w=p++(a,s)::q ∧ Witness X π h a (origin E a (g*eval E p) s):=by
  induction walk generalizing g with
  | nil=>cases mem
  | @cons x z y d w hs e rest ih=>
    obtain ⟨a,s⟩:=d
    obtain ⟨where_,next⟩:=crossing_witness X π g s a start e
    rcases List.mem_cons.mp mem with eq|late
    · subst h
      refine ⟨[],w,s,?_⟩
      simp only [DoubleDot.color_crossed,List.nil_append,nil_eval,mul_one]
      exact ⟨trivial,where_⟩
    · obtain ⟨p,q,t,split,hit⟩:=ih _ next late
      refine ⟨(a,s)::p,q,t,congrArg ((a,s)::·) split,?_⟩
      simpa only [cons_eval,mul_assoc] using hit

#print axioms find_crossing
end WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
