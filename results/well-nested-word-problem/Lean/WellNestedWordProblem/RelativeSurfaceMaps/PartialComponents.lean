import WellNestedWordProblem.RelativeSurfaceMaps.PartialPorts
import WNSurfaceGraphSewBoundarySystem
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Spanning
variable {I E K:Type} {J:I→Type} (p:(E×Bool)⊕K≃(i:I)×J i)
abbrev Component:=(seamGraph (wired p)).ConnectedComponent
variable (c:Component p)
abbrev Edges:=EdgesOn (wired p) c
abbrev Marks:={k:K // (p (.inr k)).1∈c.supp}
def forgetV (z:(i:c)×J i.val):(i:I)×J i:=⟨z.1.val,z.2⟩
theorem forget_injective:Function.Injective (forgetV p c):=by
  rintro ⟨⟨v,h⟩,j⟩ ⟨⟨w,u⟩,s⟩ eq
  obtain rfl:v=w:=congrArg Sigma.fst eq
  obtain rfl:j=s:=eq_of_heq (Sigma.mk.inj eq).2
  rfl
def forgetLabel:(Edges p c×Bool)⊕Marks p c→(E×Bool)⊕K
  | .inl (e,b)=>.inl (e.val,b)
  | .inr k=>.inr k.val
theorem label_injective:Function.Injective (forgetLabel p c):=by
  rintro (⟨e,b⟩|k) (⟨f,s⟩|j) same
  · have h:=Sum.inl.inj same
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z:E×Bool=>z.2) h))
  · cases same
  · cases same
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj same))

noncomputable def localPort:(Edges p c×Bool)⊕Marks p c→(i:c)×J i.val
  | .inl (e,true)=>⟨localSrc (wired p) c e,(p (.inl (e.val,true))).2⟩
  | .inl (e,false)=>⟨localDst (wired p) c e,(p (.inl (e.val,false))).2⟩
  | .inr k=>⟨⟨(p (.inr k.val)).1,k.property⟩,(p (.inr k.val)).2⟩

theorem forget_local (z:(Edges p c×Bool)⊕Marks p c):forgetV p c (localPort p c z)=p (forgetLabel p c z):=by
  rcases z with ⟨e,b⟩|k;cases b <;>rfl;rfl

noncomputable def partition:(Edges p c×Bool)⊕Marks p c≃(i:c)×J i.val:=Equiv.ofBijective (localPort p c) (by
  constructor
  · intro x y h
    apply label_injective p c;apply p.injective
    simpa only [←forget_local] using congrArg (forgetV p c) h
  · intro z
    obtain ⟨q,hq⟩:=p.surjective (forgetV p c z)
    have at_:((p q).1)∈c.supp:=(congrArg Sigma.fst hq).symm ▸ z.1.property
    rcases q with ⟨e,b⟩|k
    · have src:source (wired p) e∈c.supp:=by
        cases b
        · exact (together (wired p) e).trans at_
        · exact at_
      exact ⟨.inl (⟨e,src⟩,b),forget_injective p c ((forget_local p c _).trans hq)⟩
    · exact ⟨.inr ⟨k,at_⟩,forget_injective p c ((forget_local p c _).trans hq)⟩)

theorem local_tree (v:c):Nonempty (Choice (source (wired (partition p c))) (target (wired (partition p c)))):=by
  obtain ⟨T,_⟩:=component_tree (wired p) c v
  exact ⟨T⟩
#print axioms partition
#print axioms local_tree
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
