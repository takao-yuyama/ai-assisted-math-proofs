import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallColors
import WellNestedWordProblem.MalnormalSpecialQuotients.RefinedEquivalence

/-! The finite spreading quotient gives an actual finite
cubical covering local map. Opposite edges of every square
have the same colour, so even the equivalence relation defining
an entire hyperplane preserves that colour. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L V Q:Type} {E:L→L→Prop} [Group Q] (X:Local E V) (π:Artin E→*Q)
def finiteCover:=voltageCover X (π.comp (labelHom X))

theorem edge_value (a:L) {x y:V×Q} (e:(finiteCover X π).edge a x y):y.2=x.2*π (gen E a):=by
  obtain ⟨h,eq⟩:=e
  simpa only [weight,ite_true,MonoidHom.comp_apply,labelHom_gen,DoubleDot.color_crossed] using eq

theorem lift_edge (a:L) {x y:V} (p q:Q) (edge:X.edge a x y) (e:q=p*π (gen E a)):
    (finiteCover X π).edge a (x,p) (y,q):=by
  refine ⟨edge,?_⟩
  change q=p*π (gen E a)
  exact e

theorem cover_path {x y:V} {g:Artin E} (w:Path X x g y):
    Path (finiteCover X π) (x,1) g (y,π g):=by
  obtain ⟨k,path,rfl⟩:=refined_path X w
  exact voltage_path X (π.comp (labelHom X)) path

theorem transfer {x y:V×Q} {g:Artin E} (w:Path (finiteCover X π) x g y):
    Path X x.1 g y.1 ∧ y.2=x.2*π g:=by
  induction w with
  | nil=>exact ⟨.nil _,by simp⟩
  | plus a _ edge ih=>exact ⟨ih.1.plus a edge.choose,by rw [edge_value X π a edge,ih.2,map_mul,mul_assoc]⟩
  | minus a _ edge ih=>
    refine ⟨ih.1.minus a edge.choose,?_⟩
    rw [map_mul,map_inv,←mul_assoc,←ih.2,edge_value X π a edge,mul_inv_cancel_right]

theorem cover_loops (o:V):loops (finiteCover X π) (o,1)=loops X o⊓π.ker:=by
  ext g
  constructor
  · intro h
    obtain ⟨down,eq⟩:=transfer X π (show Path _ (o,1) g (o,1) from h)
    exact ⟨down,by change π g=1;simpa using eq.symm⟩
  · rintro ⟨p,e⟩
    have w:=cover_path X π (show Path X o g o from p)
    rwa [show π g=1 from e] at w

abbrev Shade (a:L):=Option (Q⧸(linkGroup E a).map π)
def markedEdge (a:L) (e:Original (finiteCover X π)):Shade π a:=by
  classical exact if e.val.1=a then some (QuotientGroup.mk e.val.2.1.2) else none

theorem constant_opposite (a:L) (p q:Original (finiteCover X π)) (opp:opposite (finiteCover X π) p q):
    markedEdge X π a p=markedEdge X π a q:=by
  classical
  obtain ⟨labels,b,comm,other⟩:=opp
  by_cases pa:p.val.1=a
  · have qa:q.val.1=a:=labels.symm.trans pa
    simp only [markedEdge,pa,qa,ite_true]
    rw [pa] at comm
    have link_:gen E b∈linkGroup E a:=Subgroup.subset_closure ⟨b,comm,rfl⟩
    have equal (u v:V×Q) (step:(finiteCover X π).edge b u v):
        (QuotientGroup.mk u.2:Q⧸(linkGroup E a).map π)=QuotientGroup.mk v.2:=by
      apply QuotientGroup.eq.mpr
      rw [edge_value X π b step,inv_mul_cancel_left]
      exact ⟨gen E b,link_,rfl⟩
    rcases other with ⟨e,_⟩|⟨e,_⟩
    · exact congrArg some (equal _ _ e)
    · exact congrArg some (equal _ _ e).symm
  · have qa:q.val.1≠a:=fun e=>pa (labels.trans e)
    simp only [markedEdge,ite_eq_right pa,ite_eq_right qa]

def shade (a:L):Hyperplane (finiteCover X π)→Shade π a:=Quot.lift (markedEdge X π a) (constant_opposite X π a)

theorem equal_shades (a:L) {x y v w:V×Q} (e:(finiteCover X π).edge a x y) (f:(finiteCover X π).edge a v w)
    (same:wall (finiteCover X π) a e=wall (finiteCover X π) a f):
    (QuotientGroup.mk x.2:Q⧸(linkGroup E a).map π)=QuotientGroup.mk v.2:=by
  classical
  have h:=congrArg (shade X π a) same
  change markedEdge X π a ⟨(a,x,y),e⟩=markedEdge X π a ⟨(a,v,w),f⟩ at h
  change (if a=a then some (QuotientGroup.mk x.2) else none : Shade π a)=(if a=a then some (QuotientGroup.mk v.2) else none : Shade π a) at h
  simpa using h

theorem spread_cover [Fintype L] (R:Nat):∃N:FiniteIndexNormalSubgroup (Artin E),
    let ρ:=QuotientGroup.mk' N.toSubgroup
    ∀(a:L) (g k:Artin E) (u v u' v':V) (e:(finiteCover X ρ).edge a (u,ρ g) (v,ρ (g*gen E a)))
      (f:(finiteCover X ρ).edge a (u',ρ k) (v',ρ (k*gen E a))),
      wall (finiteCover X ρ) a e=wall (finiteCover X ρ) a f→(wordMetric E).d g k≤R→
      (QuotientGroup.mk g:Index E a)=QuotientGroup.mk k:=by
  obtain ⟨N,wide⟩:=finite_spread E R
  exact ⟨N,fun a g k u v u' v' e f same small=>wide a g k small (equal_shades X _ a e f same)⟩

#print axioms cover_loops
#print axioms spread_cover
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
