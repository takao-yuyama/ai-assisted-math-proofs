import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSplitting
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSemidirectResidual
import WellNestedWordProblem.CubicalGeometry.FiniteTorsionCovers
import Mathlib.Data.Fintype.Option

/-! Every finitely generated right-angled Artin group is residually
finite and torsion-free. The proof inducts on the defining vertices
and uses finite coset actions for the link retract. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Artin
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

def Good (A:Type) [Group A] : Prop := Group.ResiduallyFinite A ∧ ∀a:A,IsOfFinOrder a→a=1

private theorem finite_order_image {A B:Type} [Group A] [Group B] (f:A→*B) {g:A} (tor:IsOfFinOrder g) : IsOfFinOrder (f g) := by
  obtain ⟨n,pos,eq⟩:=tor.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [←map_pow,eq,map_one]⟩

theorem good_subgroup {A B:Type} [Group A] [Group B] (f:A→*B) (inj:Function.Injective f) (good:Good B) : Good A := by
  let _:=good.1
  refine ⟨Group.residuallyFinite_iff_exists_finiteIndex.mpr (fun a ne=>detect f a (fun e=>ne (inj (e.trans f.map_one.symm)))),?_⟩
  intro a tor
  exact inj ((good.2 _ (finite_order_image f tor)).trans f.map_one.symm)

theorem permuted_torsion {B X:Type} [Group B] [MulAction B X] (base:∀b:B,IsOfFinOrder b→b=1)
    (g:Permuted B X) (tor:IsOfFinOrder g) : g=1 := by
  let π:Permuted B X→*B:=SemidirectProduct.rightHom
  let f:FreeGroup X→*Permuted B X:=SemidirectProduct.inl
  have right:g.right=1:=base (π g) (finite_order_image π tor)
  have eq:g=f g.left:=SemidirectProduct.ext rfl right
  obtain ⟨n,positive,pow⟩:=tor.exists_pow_eq_one
  have local_:g.left^n=1:=SemidirectProduct.inl_injective (φ:=action B X) (by
    change f (g.left^n)=f 1
    rw [map_pow,←eq,pow,map_one])
  exact SemidirectProduct.ext (IsMulTorsionFree.pow_left_injective (Nat.ne_of_gt positive) (local_.trans (one_pow n).symm)) right

theorem good_artin (L:Type) [Finite L] : ∀E:L→L→Prop,Good (Artin E) := by
  apply Finite.induction_empty_option (P:=fun V=>∀E:V→V→Prop,Good (Artin E))
  · intro α β e ih E
    let F:α→α→Prop:=fun a b=>E (e a) (e b)
    let forth:Artin F→*Artin E:=reindex e (fun _ _ h=>h)
    let back:Artin E→*Artin F:=reindex e.symm (fun a b h=>by simpa [F] using h)
    have eq:forth.comp back=MonoidHom.id _ := by
      apply hom_ext
      intro a
      simp only [forth,back,MonoidHom.comp_apply,reindex_gen,Equiv.apply_symm_apply,MonoidHom.id_apply]
    apply good_subgroup back _ (ih F)
    exact (show Function.LeftInverse forth back from fun g=>DFunLike.congr_fun eq g).injective
  · intro E
    have eq:(MonoidHom.id (Artin E))=1:=hom_ext (fun a=>nomatch a)
    have trivial_ (g:Artin E) : g=1:=DFunLike.congr_fun eq g
    exact ⟨Group.residuallyFinite_iff_exists_finiteIndex.mpr (fun g ne=>(ne (trivial_ g)).elim),fun g _=>trivial_ g⟩
  · intro α _ ih E
    obtain ⟨rf,tf⟩:=ih (oldGraph E)
    let _:=rf
    let r:Base E→*Base E:=filter (adjacent E)
    have good:Good (Model E):=⟨retract_permuted_rf (Link E) r (filter_mem (adjacent E)) (filter_fixes (adjacent E)),permuted_torsion tf⟩
    exact good_subgroup (encode E) (left_inverse E).injective good

theorem covers {L:Type} [Finite L] (E:L→L→Prop) : WellNestedWordProblem.CubicalGeometry.Depth.FiniteTorsionCovers (Artin E) := by
  obtain ⟨rf,tf⟩:=good_artin L E
  let _:=rf
  intro s avoid
  obtain ⟨K,miss⟩:=WellNestedWordProblem.CubicalGeometry.Depth.avoid s avoid
  exact ⟨K,miss,fun a _=>tf a⟩

#print axioms good_artin
#print axioms covers
end WellNestedWordProblem.MalnormalSpecialQuotients.Artin

