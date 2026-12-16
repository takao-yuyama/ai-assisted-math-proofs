import WNGraphPairPeripheralEnds
import GrushkoRank.Basic
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Schreier
import Mathlib.Data.ZMod.Basic

namespace WellNestedWordProblem.GraphPair.Whitehead
open Function
variable {G A C E B:Type} [Group G] [Group A] [Group C]

private theorem finite_letters [Group.FG G] (f:G≃*FreeGroup B):Finite B:=by
  classical
  obtain ⟨T,finite,p,onto⟩:=Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG G›
  let Z:=Multiplicative (ZMod 2)
  let u:Z:=Multiplicative.ofAdd (1:ZMod 2)
  have live:u≠1:=by decide +revert
  let χ (b:B):G→*Z:=(FreeGroup.lift (fun c=>if c=b then u else 1)).comp f.toMonoidHom
  let record (b:B) (t:T):Z:=χ b (p (FreeGroup.of t))
  apply Finite.of_injective record
  intro b c eq
  have hom:(χ b).comp p=(χ c).comp p:=by apply FreeGroup.ext_hom;intro t;exact congrFun eq t
  obtain ⟨v,hv⟩:=onto (f.symm (FreeGroup.of b))
  have hit:=DFunLike.congr_fun hom v
  simp only [MonoidHom.comp_apply,hv] at hit
  by_contra diff
  exact live (by simpa [χ,diff] using hit)

/-- A finitely generated group has finite free bases. -/
theorem finite_basis_of_fg [Group.FG G] (f : G ≃* FreeGroup B) : Finite B :=
  finite_letters f

private theorem nonempty_letters [Nontrivial A] (f:A≃*FreeGroup B):Nonempty B:=by
  by_contra! h
  have sub:Subsingleton A:=f.injective.subsingleton
  exact (not_nontrivial_iff_subsingleton.mpr sub) inferInstance

private theorem one_side {U V:Type} (g:U→V) (b:V→Bool) (s:Bool) (hs:∀u,b (g u)=s) (x:FreeGroup U):
    FreeGroup.map g x∈sideSubgroup b s:=by
  induction x using FreeGroup.induction_on with
  | one=>exact (sideSubgroup b s).one_mem
  | of x=>exact Subgroup.subset_closure ⟨g x,hs x,by simp⟩
  | inv_of x ih=>simpa using (sideSubgroup b s).inv_mem ih
  | mul x y hx hy=>simpa using (sideSubgroup b s).mul_mem hx hy

/-- The factors of a nontrivial free product decomposition of a finitely
generated subgroup of a free group give an actual finite, two-coloured
free basis. All elements of either free factor lie on that side. -/
theorem basis_of_factors [Group.FG G] [Nontrivial A] [Nontrivial C]
    (ι:G→*FreeGroup E) (inj:Injective ι) (e:G≃*Monoid.Coprod A C):
    ∃(L:Type) (_:Finite L) (f:G≃*FreeGroup L) (b:L→Bool),
      (∃l,b l=true) ∧ (∃l,b l=false) ∧
      (∀x:A,f (e.symm (Monoid.Coprod.inl x))∈sideSubgroup b true) ∧
      (∀x:C,f (e.symm (Monoid.Coprod.inr x))∈sideSubgroup b false):=by
  let l:A→*FreeGroup E:=ι.comp (e.symm.toMonoidHom.comp Monoid.Coprod.inl)
  let r:C→*FreeGroup E:=ι.comp (e.symm.toMonoidHom.comp Monoid.Coprod.inr)
  have il:Injective l:=inj.comp (e.symm.injective.comp Monoid.Coprod.inl_injective)
  have ir:Injective r:=inj.comp (e.symm.injective.comp Monoid.Coprod.inr_injective)
  let _ : IsFreeGroup A:=IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective il).symm
  let _ : IsFreeGroup C:=IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective ir).symm
  let X:=IsFreeGroup.Generators A
  let Y:=IsFreeGroup.Generators C
  let x:A≃*FreeGroup X:=IsFreeGroup.toFreeGroup A
  let y:C≃*FreeGroup Y:=IsFreeGroup.toFreeGroup C
  let f:=e.trans ((MulEquiv.coprodCongr x y).trans MarshallHall.binaryFreeProductEquiv)
  let b:X⊕Y→Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨i⟩:=nonempty_letters x
  obtain ⟨j⟩:=nonempty_letters y
  refine ⟨_,finite_letters f,f,b,⟨Sum.inl i,rfl⟩,⟨Sum.inr j,rfl⟩,?_,?_⟩
  · intro v
    simpa [f] using one_side (g:=@Sum.inl X Y) b true (fun _=>rfl) (x v)
  · intro v
    have eq:f (e.symm (Monoid.Coprod.inr v))=FreeGroup.map Sum.inr (y v):=by
      change MarshallHall.binaryFreeProductEquiv ((MulEquiv.coprodCongr x y) (e (e.symm _)))=_
      rw [e.apply_symm_apply]
      rfl
    rw [eq]
    exact one_side (g:=@Sum.inr X Y) b false (fun _=>rfl) (y v)

#print axioms basis_of_factors
end WellNestedWordProblem.GraphPair.Whitehead
