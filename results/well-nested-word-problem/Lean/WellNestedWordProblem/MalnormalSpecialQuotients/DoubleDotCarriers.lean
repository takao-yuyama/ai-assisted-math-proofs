import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCover
import WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction
import Mathlib.Logic.Relation

/-! Two oriented edges of one colour are dual to the same
hyperplane precisely when their initial vertices are joined using
the link colours. Such a path carries the terminal endpoint along
an equally labelled path on the opposite side. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

def link (E:L→L→Prop) (a b:L):=E a b ∨ E b a

private theorem square {a b:L} (adj:link E a b) : Independent (X.edge a) (X.edge b):=
  adj.elim (X.corners a b) (fun h=>(X.corners b a h).symm)

theorem carry (a:L) {x y u:V} (e:X.edge a x y) {g:Artin (LabelRestriction.graph E (link E a))}
    (p:Path (sublocal (link E a) X) x g u) :
    ∃(v:V) (f:X.edge a u v),wall X a e=wall X a f ∧ Path (sublocal (link E a) X) y g v := by
  induction p with
  | nil => exact ⟨y,e,rfl,.nil _⟩
  | @plus u v g b _ old ih =>
    obtain ⟨t,ut,same,p⟩:=ih
    obtain ⟨z,tz,vz⟩:=(square X b.property).pp ut old
    exact ⟨z,vz,same.trans (parallel X true true a b.val b.property ut old tz vz),p.plus b tz⟩
  | @minus u v g b _ old ih =>
    obtain ⟨t,ut,same,p⟩:=ih
    obtain ⟨z,tz,vz⟩:=(square X b.property).pn ut old
    exact ⟨z,vz,same.trans (parallel X true false a b.val b.property ut old tz vz),p.minus b tz⟩

private def relation (a:L) (p q:Original X) : Prop :=
  (p.val.1=a ↔ q.val.1=a) ∧ (p.val.1=a → ∃g,Path (sublocal (link E a) X) p.val.2.1 g q.val.2.1)

private theorem transport (a:L) {p q:Original X} (h:Relation.EqvGen (opposite X) p q) : relation X a p q := by
  induction h with
  | rel p q e =>
    obtain ⟨same,b,comm,h⟩:=e
    refine ⟨same ▸ Iff.rfl,?_⟩
    intro hit
    let t:{b:L // link E a b}:=⟨b,hit ▸ comm⟩
    rcases h with ⟨f,_⟩|⟨f,_⟩
    · exact ⟨_,Path.forward (X:=sublocal (link E a) X) t f⟩
    · exact ⟨_,Path.backward (X:=sublocal (link E a) X) t f⟩
  | refl p => exact ⟨Iff.rfl,fun _=>⟨1,.nil _⟩⟩
  | symm p q _ ih =>
    refine ⟨ih.1.symm,?_⟩
    intro hit
    obtain ⟨g,f⟩:=ih.2 (ih.1.mpr hit)
    exact ⟨_,f.reverse⟩
  | trans p q r _ _ ih jh =>
    refine ⟨ih.1.trans jh.1,?_⟩
    intro hit
    obtain ⟨g,f⟩:=ih.2 hit
    obtain ⟨k,t⟩:=jh.2 (ih.1.mp hit)
    exact ⟨_,f.append t⟩

theorem same_wall (a:L) {x y u v:V} (e:X.edge a x y) (f:X.edge a u v) :
    wall X a e=wall X a f ↔ ∃g,Path (sublocal (link E a) X) x g u := by
  constructor
  · intro eq
    exact (transport X a (p:=⟨(a,x,y),e⟩) (q:=⟨(a,u,v),f⟩) (Quot.eqvGen_exact eq)).2 rfl
  · rintro ⟨g,p⟩
    obtain ⟨v',e',same,_⟩:=carry X a e p
    obtain rfl:v'=v:=(X.injective_edges a).next e' f
    exact same

#print axioms same_wall
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

