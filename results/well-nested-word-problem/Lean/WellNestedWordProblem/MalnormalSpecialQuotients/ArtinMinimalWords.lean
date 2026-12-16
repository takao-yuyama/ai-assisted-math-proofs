import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinColorReduction
import Mathlib.Data.List.Perm.Basic

/-! An Artin word is shortest exactly when every colour reading
is reduced. All shortest representatives of an element differ
by interchanges of consecutive commuting generators. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L:Type} (E:L→L→Prop)

theorem shortest (w:Word L):∃u,eval E u=eval E w ∧ Minimal E u:=by
  classical
  let P (n:Nat):Prop:=∃u:Word L,eval E u=eval E w ∧ u.length=n
  have ex:∃n,P n:=⟨_,w,rfl,rfl⟩
  obtain ⟨u,eq,len⟩:=Nat.find_spec ex
  exact ⟨u,eq,fun v same=>len ▸ Nat.find_min' ex ⟨v,same.trans eq,rfl⟩⟩

theorem trace_length [DecidableEq L] (a:L) (g:Artin E) (w:Word L):
    (trace E a g w).length=(w.map Prod.fst).count a:=by
  classical
  induction w generalizing g with
  | nil=>simp [trace]
  | cons d w ih=>
    obtain ⟨b,s⟩:=d
    by_cases ab:a=b
    · subst b;simp [trace,ih]
    · simp [trace,ab,Ne.symm ab,ih]

theorem minimal_of_reduced (g:Artin E) (w:Word L) (red:∀a,FreeGroup.IsReduced (trace E a g w)):Minimal E w:=by
  classical
  obtain ⟨u,eq,mu⟩:=shortest E w
  have same:(u.map Prod.fst).Perm (w.map Prod.fst):=by
    apply List.perm_iff_count.mpr
    intro a
    rw [←trace_length E a g u,←trace_length E a g w]
    apply congrArg List.length
    have h:=congrArg FreeGroup.toWord (single_valued E a g eq)
    rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk,FreeGroup.isReduced_iff_reduce_eq.mp (reduced E a g u mu),
      FreeGroup.isReduced_iff_reduce_eq.mp (red a)] at h
    exact h
  have len:u.length=w.length:=by simpa using same.length_eq
  intro v ev
  exact len ▸ mu v (ev.trans eq.symm)

inductive Swaps:Word L→Word L→Prop
| refl (w):Swaps w w
| cons d {u v}:Swaps u v→Swaps (d::u) (d::v)
| swap (d e:L×Bool) (w):link E d.1 e.1→Swaps (d::e::w) (e::d::w)
| trans {u v w}:Swaps u v→Swaps v w→Swaps u w

theorem slide (d:L×Bool) (p q:Word L) (link_:∀b∈p,link E d.1 b.1):
    Swaps E (p++d::q) (d::(p++q)):=by
  induction p with
  | nil=>exact .refl _
  | cons b p ih=>
    refine .trans (.cons b (ih (fun x hx=>link_ x (List.mem_cons_of_mem _ hx)))) (.swap b d _ ?_)
    exact (link_ b List.mem_cons_self).elim Or.inr Or.inl

theorem swaps_eval {u v:Word L} (steps:Swaps E u v):eval E u=eval E v:=by
  induction steps with
  | refl=>rfl
  | cons d _ ih=>rw [cons_eval,cons_eval,ih]
  | swap d e w edge=>rw [cons_eval,cons_eval,←mul_assoc,(commutes E d.1 d.2 e.2 e.1 edge).eq,mul_assoc,←cons_eval,←cons_eval]
  | trans _ _ h k=>exact h.trans k

theorem swaps_length {u v:Word L} (steps:Swaps E u v):u.length=v.length:=by
  induction steps with
  | refl=>rfl
  | cons d _ ih=>simp [ih]
  | swap=>rfl
  | trans _ _ h k=>exact h.trans k

theorem swaps_minimal {u v:Word L} (steps:Swaps E u v) (mu:Minimal E u):Minimal E v:=by
  intro p eq
  rw [←swaps_length E steps]
  exact mu p (eq.trans (swaps_eval E steps).symm)

theorem shortest_swaps (v u:Word L) (mv:Minimal E v) (mu:Minimal E u) (eq:eval E u=eval E v):Swaps E u v:=by
  classical
  induction v generalizing u with
  | nil=>
    have l:=mu [] eq.symm
    obtain rfl: u=[]:=List.length_eq_zero_iff.mp (by simpa using l)
    exact .refl _
  | cons d t ih=>
    obtain ⟨a,s⟩:=d
    have traceEq:=same_crossings E a 1 mu mv eq
    rw [trace,ite_eq_left rfl] at traceEq
    obtain ⟨p,q,split,_,coset,_⟩:=first_crossing E a 1 u _ _ _ traceEq
    subst u
    have sub:Minimal E p:=minimal_subword E [] p ((a,s)::q) mu
    have inLink:eval E p∈linkGroup E a:=by
      simpa using QuotientGroup.eq.mp coset.symm
    have move:=slide E (a,s) p q (supported E _ p sub inLink)
    have m:=tail_minimal E (swaps_minimal E move mu)
    have e:eval E (p++q)=eval E t:=mul_left_cancel ((swaps_eval E move).symm.trans eq)
    exact .trans move (.cons _ (ih _ (tail_minimal E mv) m e))

#print axioms shortest_swaps
#print axioms minimal_of_reduced
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
