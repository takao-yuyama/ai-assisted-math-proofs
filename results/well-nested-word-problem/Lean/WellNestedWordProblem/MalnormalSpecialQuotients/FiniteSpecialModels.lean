import WellNestedWordProblem.MalnormalSpecialQuotients.SpecialCovers
import WNBassPeripheralCharacters
import Mathlib.GroupTheory.Schreier

/-! A finite local Salvetti model is a finite set of vertices and a
finite set of oriented edge labels. Each commuting pair fills every
corner. The based group is specified by all labels of based loops. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

def FiniteSpecialModel (G:Type) [Group G] : Prop :=
  ∃(L V:Type) (_:Finite L) (_:Finite V) (E:L→L→Prop),(∀a b,E a b → E b a) ∧ (∀a,¬ E a a) ∧
    ∃(X:Local E V) (o:V),Nonempty (G≃*loops X o)

def VirtualFiniteSpecialModel (G:Type) [Group G] : Prop :=
  ∃H:Subgroup G,H.FiniteIndex ∧ FiniteSpecialModel H

theorem model_covers {G:Type} [Group G] (h:VirtualFiniteSpecialModel G) :
    WellNestedWordProblem.CubicalGeometry.Depth.FiniteTorsionCovers G := by
  obtain ⟨H,idx,L,V,finL,finV,E,_,_,X,o,⟨e⟩⟩:=h
  exact virtually_artin_covers E H ((loops X o).subtype.comp e.toMonoidHom)
    (Subtype.val_injective.comp e.injective)

theorem model_transport {G H:Type} [Group G] [Group H] (e:G≃*H)
    (h:VirtualFiniteSpecialModel G) : VirtualFiniteSpecialModel H := by
  obtain ⟨A,idx,L,V,fL,fV,E,symm,irrefl,X,o,⟨u⟩⟩:=h
  exact ⟨A.map e.toMonoidHom,Subgroup.FiniteIndex.map_of_surjective A e.surjective,
    L,V,fL,fV,E,symm,irrefl,X,o,⟨(e.subgroupMap A).symm.trans u⟩⟩

private theorem finite_free_basis {G B:Type} [Group G] [Group.FG G] (e:G≃*FreeGroup B) :
    Finite B := by
  classical
  let A:=Multiplicative (ZMod 2)
  let nonzero:A:=Multiplicative.ofAdd (1:ZMod 2)
  have ne:nonzero≠1:=by decide +revert
  let χ (b:B):G→*A:=(FreeGroup.lift (fun c=>if c=b then nonzero else 1)).comp e.toMonoidHom
  let _ : Finite (G→*A):=WellNestedWordProblem.BassSerre.CyclicVertex.finite_characters
  apply Finite.of_injective χ
  intro b c h
  by_contra diff
  have eq:=DFunLike.congr_fun h (e.symm (FreeGroup.of b))
  exact ne (by simpa [χ,diff] using eq)

private def rose (B:Type) : Local (fun (_ _:B)=>False) Unit where
  edge:=fun _ _ _=>True
  injective_edges:=fun _=>⟨fun _ _=>Subsingleton.elim ..,fun _ _=>Subsingleton.elim ..⟩
  corners:=fun _ _ e=>e.elim

private theorem rose_group (B:Type):Nonempty (FreeGroup B≃*loops (rose B) ()):=by
  let E:=fun (_ _:B)=>False
  let f:FreeGroup B→*Artin E:=FreeGroup.lift (gen E)
  let r:Artin E→*FreeGroup B:=artinLift FreeGroup.of (fun _ _ h=>False.elim h)
  have left:r.comp f=MonoidHom.id _:=by
    apply FreeGroup.ext_hom
    intro b
    simpa [f] using artinLift_gen FreeGroup.of (fun (a b:B) (h:E a b)=>False.elim h) b
  have right:f.comp r=MonoidHom.id _:=by
    apply Artin.hom_ext
    intro b
    simp [r,f,artinLift_gen]
  let eqv:FreeGroup B≃*Artin E:=MulEquiv.ofBijective f
    ⟨Function.LeftInverse.injective (fun x=>DFunLike.congr_fun left x),
      Function.RightInverse.surjective (fun x=>DFunLike.congr_fun right x)⟩
  have all_:loops (rose B) ()=⊤:=by
    apply top_unique
    intro g _
    apply PresentedGroup.generated_by (relators E) (loops (rose B) ()) _ g
    intro b
    exact Path.forward (X:=rose B) b (u:=()) (v:=()) trivial
  exact ⟨eqv.trans (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr all_.symm))⟩

theorem free_model {G:Type} [Group G] [Group.FG G] [IsFreeGroup G] : FiniteSpecialModel G:=by
  let e:=IsFreeGroup.toFreeGroup G
  let B:=IsFreeGroup.Generators G
  obtain ⟨r⟩:=rose_group B
  exact ⟨B,Unit,finite_free_basis e,inferInstance,fun _ _=>False,fun _ _ h=>h.elim,fun _ h=>h.elim,
    rose B,(),⟨e.trans r⟩⟩

theorem virtually_free_model {G:Type} [Group G] [Group.FG G]
    (vf:∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H):VirtualFiniteSpecialModel G:=by
  obtain ⟨H,idx,fr⟩:=vf
  exact ⟨H,idx,free_model⟩

#print axioms model_covers
#print axioms model_transport
#print axioms virtually_free_model
end WellNestedWordProblem.MalnormalSpecialQuotients
