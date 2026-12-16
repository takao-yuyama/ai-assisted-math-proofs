import WNSurfaceGraphSpineCharts
namespace WellNestedWordProblem.SurfaceGraph.Spanning
variable {A V E D:Type}

/-- Two labelled injections into a finite set extend to a permutation
carrying each point in the first copy to the corresponding point in the second. -/
theorem extend_arrows [Finite V] (s t:A↪V) : ∃p:Equiv.Perm V,∀a,p (s a)=t a := by
  classical
  let R:=Set.range s
  let S:=Set.range t
  let e:R≃S:=(Equiv.ofInjective s s.injective).symm.trans (Equiv.ofInjective t t.injective)
  let split (T:Set V):T⊕(Tᶜ:Set V) ≃ V:=Equiv.sumCompl (·∈T)
  have size (T:Set V) : Nat.card T+Nat.card (Tᶜ:Set V)=Nat.card V := by
    rw [←Nat.card_sum]; exact Nat.card_congr (split T)
  have equal:Nat.card (Rᶜ:Set V)=Nat.card (Sᶜ:Set V):=by
    have u:=size R; have v:=size S; have h:=Nat.card_congr e; omega
  let f:(Rᶜ:Set V)≃(Sᶜ:Set V):=(Finite.card_eq.mp equal).some
  let p:Equiv.Perm V:=(split R).symm.trans ((e.sumCongr f).trans (split S))
  refine ⟨p,fun a=>?_⟩
  let j:R:=⟨s a,⟨a,rfl⟩⟩
  have h:(split R).symm (s a)=Sum.inl j := ((split R).symm_apply_eq).mpr rfl
  change (split S) ((e.sumCongr f) ((split R).symm (s a)))=t a
  rw [h]
  change (e j).val=t a
  have back:(Equiv.ofInjective s s.injective).symm j=a:=(Equiv.ofInjective s s.injective).injective (by simp [j])
  change t ((Equiv.ofInjective s s.injective).symm j)=t a
  rw [back]

structure Folded (src dst:E→V) (l:E→D) : Prop where
  outgoing : ∀e f,l e=l f→src e=src f→e=f
  incoming : ∀e f,l e=l f→dst e=dst f→e=f

theorem Folded.moves [Finite V] {src dst:E→V} {l:E→D} (h:Folded src dst l) (j:D) :
    ∃p:Equiv.Perm V,∀e,l e=j → p (dst e)=src e := by
  let K:={e:E // l e=j}
  let s:K↪V:=⟨dst∘Subtype.val,fun a b eq=>Subtype.ext (h.incoming _ _ (a.property.trans b.property.symm) eq)⟩
  let t:K↪V:=⟨src∘Subtype.val,fun a b eq=>Subtype.ext (h.outgoing _ _ (a.property.trans b.property.symm) eq)⟩
  obtain ⟨p,spec⟩:=extend_arrows s t; exact ⟨p,fun e he=>spec ⟨e,he⟩⟩

#print axioms Folded.moves
end WellNestedWordProblem.SurfaceGraph.Spanning
