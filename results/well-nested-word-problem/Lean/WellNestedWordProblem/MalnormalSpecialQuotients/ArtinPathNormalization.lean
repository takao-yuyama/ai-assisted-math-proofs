import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMinimalWords

/-! A path in a locally convex labelled cube complex can be
shortened by square moves and cancellations. In fact every
shortest word with its Artin label can be read from the same
initial vertex to the same terminal vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

inductive Reads:V→Word L→V→Prop
| nil (x):Reads x [] x
| cons {x y z:V} (d:L×Bool) {w}:step X d.2 d.1 x y→Reads y w z→Reads x (d::w) z

theorem step_reverse (d:L×Bool) {x y:V} (h:step X d.2 d.1 x y):step X (!d.2) d.1 y x:=by
  obtain ⟨a,s⟩:=d;cases s <;>exact h

theorem square_move (d e:L×Bool) {x y z:V} (link_:link E d.1 e.1)
    (xy:step X d.2 d.1 x y) (yz:step X e.2 e.1 y z):
    ∃w,step X e.2 e.1 x w ∧ step X d.2 d.1 w z:=by
  have yx:=step_reverse X d xy
  rcases link_ with de|ed
  · obtain ⟨w,xw,zw⟩:=signed_corners X (!d.2) e.2 d.1 e.1 de yx yz
    exact ⟨w,xw,by simpa using step_reverse X (d.1,!d.2) zw⟩
  · obtain ⟨w,zw,xw⟩:=signed_corners X e.2 (!d.2) e.1 d.1 ed yz yx
    exact ⟨w,xw,by simpa using step_reverse X (d.1,!d.2) zw⟩

theorem swapped_path {x y:V} {u v:Word L} (moves:Swaps E u v) (read:Reads X x u y):Reads X x v y:=by
  induction moves generalizing x y with
  | refl=>exact read
  | cons d _ ih=>cases read with | cons _ step tail=>exact .cons d step (ih tail)
  | swap d e w edge=>
    cases read with | cons _ xd rest=>
      cases rest with | cons _ ye tail=>
        obtain ⟨_,xe,zd⟩:=square_move X d e edge xd ye
        exact .cons e xe (.cons d zd tail)
  | trans _ _ h k=>exact k (h read)

theorem back {a:L} {s:Bool} {x y z:V} (xy:step X s a x y) (yz:step X (!s) a y z):x=z:=by
  cases s
  · exact (X.injective_edges a).next xy yz
  · exact (X.injective_edges a).prev xy yz

theorem prepend_shortest (d:L×Bool) (w:Word L) (mw:Minimal E w):
    Minimal E (d::w) ∨ ∃u:Word L,Swaps E w ((d.1,!d.2)::u) ∧ Minimal E u:=by
  classical
  by_cases ok:Minimal E (d::w)
  · exact .inl ok
  right
  have bad:¬∀a,FreeGroup.IsReduced (trace E a 1 (d::w)):=fun h=>ok (minimal_of_reduced E 1 _ h)
  obtain ⟨a,fail⟩:=not_forall.mp bad
  obtain ⟨b,s⟩:=d
  by_cases eq:a=b
  · subst b
    rw [trace,ite_eq_left rfl] at fail
    cases et:trace E a 1 w with
    | nil=>rw [et] at fail;exact (fail FreeGroup.IsReduced.singleton).elim
    | cons head tail=>
      obtain ⟨c,t⟩:=head
      rw [et] at fail
      have r:FreeGroup.IsReduced ((c,t)::tail):=et ▸ reduced E a 1 w mw
      have bad:¬((QuotientGroup.mk 1:Index E a)=c→s=t):=fun k=>fail (FreeGroup.isReduced_cons_cons.mpr ⟨k,r⟩)
      obtain ⟨coset,sign⟩:=Classical.not_imp.mp bad
      have neg:t=(!s):=by cases t <;>cases s <;>simp_all
      obtain ⟨p,q,split,none,eq,_⟩:=first_crossing E a 1 w c t tail et
      subst w
      have member:eval E p∈linkGroup E a:=by simpa using QuotientGroup.eq.mp (coset.trans eq.symm)
      have inside:=supported E (link E a) p (minimal_subword E [] p ((a,t)::q) mw) member
      have move:=slide E (a,t) p q inside
      exact ⟨p++q,by simpa [neg] using move,tail_minimal E (swaps_minimal E move mw)⟩
  · rw [trace,ite_eq_right eq] at fail
    exact (fail (reduced E a _ w mw)).elim

theorem shorten {x y:V} {w:Word L} (read:Reads X x w y):∃u,eval E u=eval E w ∧ Minimal E u ∧ Reads X x u y:=by
  induction read with
  | nil=>exact ⟨[],rfl,fun _ _=>Nat.zero_le _,.nil _⟩
  | @cons x y z d w xy tail ih=>
    obtain ⟨v,ev,mv,walk⟩:=ih
    rcases prepend_shortest (E:=E) d v mv with good|⟨u,move,mu⟩
    · exact ⟨d::v,by rw [cons_eval,cons_eval,ev],good,.cons _ xy walk⟩
    · cases swapped_path X move walk with
      | cons _ yz upath=>
        obtain rfl:=back X xy yz
        refine ⟨u,?_,mu,upath⟩
        rw [cons_eval,←ev,swaps_eval E move,cons_eval,signed_inv,mul_inv_cancel_left]

theorem any_shortest {x y:V} {w u:Word L} (read:Reads X x w y) (mu:Minimal E u) (eq:eval E u=eval E w):Reads X x u y:=by
  obtain ⟨v,ev,mv,walk⟩:=shorten X read
  exact swapped_path X (shortest_swaps E u v mu mv (ev.trans eq.symm)) walk

#print axioms any_shortest
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
