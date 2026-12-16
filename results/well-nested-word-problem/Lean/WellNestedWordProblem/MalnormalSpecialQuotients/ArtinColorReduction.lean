import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinColorReadings

/-! On a shortest signed Artin word, the reading of each colour
is already freely reduced. Equal shortest words therefore have
literally equal ordered lists of crossings of every colour. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L:Type} (E:L→L→Prop) (a:L)

theorem first_crossing (g:Artin E) (w:Word L) (c:Index E a) (s:Bool) (tail:List (Index E a×Bool))
    (eq:trace E a g w=(c,s)::tail):∃u v:Word L,w=u++(a,s)::v ∧ (∀d∈u,a≠d.1) ∧
      QuotientGroup.mk (g*eval E u)=c ∧ trace E a (g*eval E u) v=tail:=by
  classical
  induction w generalizing g with
  | nil=>simp [trace] at eq
  | cons d w ih=>
    obtain ⟨b,t⟩:=d
    by_cases ab:a=b
    · subst b
      simp only [trace,ite_eq_left rfl,List.cons.injEq,Prod.mk.injEq] at eq
      obtain ⟨⟨ec,rfl⟩,tailEq⟩:=eq
      exact ⟨[],w,rfl,by simp,by simpa using ec,by simpa using tailEq⟩
    · rw [trace,ite_eq_right ab] at eq
      obtain ⟨u,v,ew,none,start,last⟩:=ih _ eq
      refine ⟨(b,t)::u,v,congrArg ((b,t)::·) ew,?_,?_,?_⟩
      · intro d hd;rcases List.mem_cons.mp hd with rfl|inside
        · exact ab
        · exact none _ inside
      · simpa only [cons_eval,mul_assoc] using start
      · simpa only [cons_eval,mul_assoc] using last

theorem tail_minimal {d:L×Bool} {w:Word L} (short:Minimal E (d::w)):Minimal E w:=by
  intro v same
  have h:=short (d::v) (by rw [cons_eval,cons_eval,same]);simpa using h

theorem reduced (g:Artin E) (w:Word L) (short:Minimal E w):FreeGroup.IsReduced (trace E a g w):=by
  classical
  induction w generalizing g with
  | nil=>simp [trace]
  | cons d w ih=>
    obtain ⟨b,t⟩:=d
    have sub:=tail_minimal E short
    by_cases ab:a=b
    · subst b
      rw [trace,ite_eq_left rfl]
      cases er:trace E a g w with
      | nil=>apply FreeGroup.IsReduced.singleton
      | cons e tail=>
        obtain ⟨c,s⟩:=e
        refine FreeGroup.isReduced_cons_cons.mpr ⟨?_,er ▸ ih g sub⟩
        intro same
        obtain ⟨u,v,ew,_,start,_⟩:=first_crossing E a g w c s tail er
        by_contra neq
        have opposite:s=(!t):=by cases t <;>cases s <;>simp_all
        have ec:(QuotientGroup.mk g:Index E a)=QuotientGroup.mk (g*eval E u):=same.trans start.symm
        have member:eval E u∈linkGroup E a:=by simpa only [inv_mul_cancel_left] using QuotientGroup.eq.mp ec
        apply no_backtrack E a t [] u v _ member
        simpa only [List.nil_append,ew,opposite] using short
    · rw [trace,ite_eq_right ab];exact ih _ sub

theorem same_crossings (g:Artin E) {u v:Word L} (mu:Minimal E u) (mv:Minimal E v) (same:eval E u=eval E v):
    trace E a g u=trace E a g v:=by
  classical
  have eq:=congrArg FreeGroup.toWord (single_valued E a g same)
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp (reduced E a g u mu),
    FreeGroup.isReduced_iff_reduce_eq.mp (reduced E a g v mv)] at eq
  exact eq

#print axioms same_crossings
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
