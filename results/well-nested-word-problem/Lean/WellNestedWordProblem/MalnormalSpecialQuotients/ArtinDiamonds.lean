import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopment

/-! If two shortest paths to one Artin element start with
different edges, both initial edges occur in a common square
on such paths. The square lies in every convex local development
containing the two endpoints. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L:Type} (E:L→L→Prop)

theorem initial_diamond (a b:L) (s t:Bool) (u v:Word L)
    (mu:Minimal E ((a,s)::u)) (mv:Minimal E ((b,t)::v)) (eq:eval E ((a,s)::u)=eval E ((b,t)::v)):
    (a,s)=(b,t) ∨ (a≠b ∧ link E a b ∧ ∃w:Word L,
      Swaps E ((a,s)::u) ((a,s)::(b,t)::w) ∧ Swaps E ((b,t)::v) ((b,t)::(a,s)::w)):=by
  classical
  have ce:=same_crossings E b 1 mu mv eq
  have rhs:trace E b 1 ((b,t)::v)=(QuotientGroup.mk 1,t)::trace E b 1 v:=by rw [trace,ite_eq_left rfl]
  rw [rhs] at ce
  by_cases ab:a=b
  · subst b
    rw [trace,ite_eq_left rfl] at ce
    exact .inl (congrArg (fun p:Index E a×Bool=>(a,p.2)) (List.cons.inj ce).1)
  · right
    rw [trace,ite_eq_right (Ne.symm ab)] at ce
    obtain ⟨p,q,split,no,c,_⟩:=first_crossing E b _ u _ _ _ ce
    subst u
    have sub:Minimal E ((a,s)::p):=by
      apply minimal_subword E [] ((a,s)::p) ((b,t)::q)
      exact mu
    have inside:eval E ((a,s)::p)∈linkGroup E b:=by
      simpa only [cons_eval,one_mul,inv_one] using QuotientGroup.eq.mp c.symm
    have good:=supported E _ _ sub inside
    have ba:link E b a:=good (a,s) List.mem_cons_self
    have move₁:Swaps E ((a,s)::(p++(b,t)::q)) ((a,s)::(b,t)::(p++q)):=
      .cons _ (slide E (b,t) p q fun d hd=>good d (List.mem_cons_of_mem _ hd))
    have move₂:=Swaps.swap (E:=E) (a,s) (b,t) (p++q) (ba.elim Or.inr Or.inl)
    have e:=eq.symm.trans (swaps_eval E (move₁.trans move₂))
    exact ⟨ab,ba.elim Or.inr Or.inl,p++q,move₁,
       shortest_swaps E _ _ (swaps_minimal E (move₁.trans move₂) mu) mv e⟩

#print axioms initial_diamond
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
