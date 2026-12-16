import WNResidualFreeLamps

/-! Finite free-product decompositions, and composition of such
decompositions by the universal property. -/
namespace WellNestedWordProblem.ResidualFreeFactors

structure Factorization (G:Type) [Group G] where
  I : Type
  finite : Fintype I
  F : I→Type
  groups : ∀i,Group (F i)
  nontrivial : ∀i,Nontrivial (F i)
  iso : Monoid.CoprodI F ≃* G
attribute [instance] Factorization.finite Factorization.groups Factorization.nontrivial

namespace Factorization
variable {G:Type} [Group G]

def single (G:Type) [Group G] [Nontrivial G] : Factorization G where
  I := Unit
  finite := inferInstance
  F := fun _=>G
  groups := fun _=>inferInstance
  nontrivial := fun _=>inferInstance
  iso := {
    toFun := Monoid.CoprodI.lift (fun _:Unit=>MonoidHom.id G)
    invFun := fun x:G=>Monoid.CoprodI.of (M:=fun _:Unit=>G) (i:=()) x
    left_inv := by
      intro x
      let p : Monoid.CoprodI (fun _:Unit=>G)→* G := Monoid.CoprodI.lift (fun _=>MonoidHom.id _)
      have h : (Monoid.CoprodI.of (i:=())).comp p = MonoidHom.id _ := by
        apply Monoid.CoprodI.ext_hom
        rintro ⟨⟩
        rfl
      exact DFunLike.congr_fun h x
    right_inv := fun _=>rfl
    map_mul' := map_mul _ }

variable (d:Factorization G) (k:∀i,Factorization (d.F i))
private abbrev refinedFamily (x:Σi,(k i).I) := (k x.1).F x.2

private def pack : Monoid.CoprodI (refinedFamily d k) →* Monoid.CoprodI d.F :=
  Monoid.CoprodI.lift fun j=>(Monoid.CoprodI.of (i:=j.1)).comp
    ((k j.1).iso.toMonoidHom.comp (Monoid.CoprodI.of (i:=j.2)))

private def insertBlock (i:d.I) : Monoid.CoprodI (k i).F →* Monoid.CoprodI (refinedFamily d k) :=
  Monoid.CoprodI.lift fun j=>Monoid.CoprodI.of (M:=refinedFamily d k) (i:=⟨i,j⟩)

private def unpack : Monoid.CoprodI d.F →* Monoid.CoprodI (refinedFamily d k) :=
  Monoid.CoprodI.lift fun i=>(insertBlock d k i).comp (k i).iso.symm.toMonoidHom

private theorem unpack_pack : (unpack d k).comp (pack d k) = MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  rintro ⟨i,j⟩
  apply MonoidHom.ext
  intro x
  simp [unpack,pack,insertBlock]

private theorem pack_unpack : (pack d k).comp (unpack d k) = MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  intro i
  have block : (pack d k).comp (insertBlock d k i) =
      (Monoid.CoprodI.of (M:=d.F) (i:=i)).comp (k i).iso.toMonoidHom := by
    apply Monoid.CoprodI.ext_hom
    intro j
    apply MonoidHom.ext
    intro x
    simp [pack,insertBlock]
  apply MonoidHom.ext
  intro x
  have h := DFunLike.congr_fun block ((k i).iso.symm x)
  simpa [unpack] using h

def refine : Factorization G where
  I := Σi,(k i).I
  finite := inferInstance
  F := refinedFamily d k
  groups := fun j=>(k j.1).groups j.2
  nontrivial := fun j=>(k j.1).nontrivial j.2
  iso := MulEquiv.trans {
    toFun := pack d k
    invFun := unpack d k
    left_inv := fun x=>DFunLike.congr_fun (unpack_pack d k) x
    right_inv := fun x=>DFunLike.congr_fun (pack_unpack d k) x
    map_mul' := map_mul _ } d.iso

theorem card_refine : Fintype.card (d.refine k).I = ∑i,Fintype.card (k i).I :=
  Fintype.card_sigma

end Factorization
end WellNestedWordProblem.ResidualFreeFactors
#print axioms WellNestedWordProblem.ResidualFreeFactors.Factorization.refine
