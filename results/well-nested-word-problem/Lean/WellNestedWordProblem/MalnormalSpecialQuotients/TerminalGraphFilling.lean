import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraphDecoding
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFaceGroups
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! The filled based group of the actual terminal attachment graph
embeds in a free product of its finite peripheral quotients and
free generators. This also gives a normal finite-index free
subgroup when the component and port sets are finite. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Frames WellNestedWordProblem.MalnormalSpecialQuotients.Attachments WellNestedWordProblem.MalnormalSpecialQuotients.Terminal
noncomputable section
variable {B R U:Type} [Preorder R] (A:Ports B R U)
variable (N:(i:Index R)→Subgroup (LocalGroup i)) [∀i,(N i).Normal] (o:Large A)

theorem faithful : Function.Injective (encoded A N o) := by
  let Q:=End o ⧸ nucleus A N o
  let π:End o→*Q:=QuotientGroup.mk' _
  let T:=transport o⋙SingleObj.mapHom _ _ π
  have kill:∀i,N i≤(atBase (redTarget A T) (origin i)).ker:=by
    intro i n hn
    change π (localAt A o i n)=1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i,n,hn,rfl⟩)
  let ret:=decoder A N T kill
  have left:Function.LeftInverse ret (encoded A N o):=by
    intro x
    obtain ⟨g,rfl⟩:=QuotientGroup.mk'_surjective (nucleus A N o) x
    change decoder A N T kill ((reading A N).map g)=π g
    exact (decoded A N T kill g).trans (congrArg π (value_loop o g))
  exact left.injective

theorem free_normal [Finite R] [∀i,(N i).FiniteIndex] :
    ∃K:Subgroup (End o ⧸ nucleus A N o),K.Normal ∧ K.FiniteIndex ∧ IsFreeGroup K := by
  let f:=encoded A N o
  let H:=(sheet (FinPart N) (J:=FreeGroupoid R⊕U)).ker
  obtain ⟨_,free⟩:=free_cover (FinPart N) (J:=FreeGroupoid R⊕U)
  let K:=H.comap f
  let emb:K→*H:=(f.comp K.subtype).codRestrict H (fun z=>z.property)
  have inj:Function.Injective emb:=fun x y h=>Subtype.ext (faithful A N o (congrArg Subtype.val h))
  refine ⟨K,inferInstanceAs (H.comap f).Normal,inferInstanceAs (H.comap f).FiniteIndex,?_⟩
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective inj).symm

theorem finite_model [Finite B] [Finite R] [∀i,(N i).FiniteIndex] :
    VirtualFiniteSpecialModel (End o ⧸ nucleus A N o) := by
  let _ : Finite (Sites A):=inferInstanceAs (Finite (B⊕R))
  let _ : Group.FG (End o):=finite_presentation_generators o
  obtain ⟨K,_,idx,free⟩:=free_normal A N o
  exact virtually_free_model ⟨K,idx,free⟩

#print axioms faithful
#print axioms free_normal
#print axioms finite_model
end
end WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph

