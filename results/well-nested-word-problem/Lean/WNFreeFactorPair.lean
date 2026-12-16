import WNResidualFreeRefine
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Rank

namespace WellNestedWordProblem.ResidualFreeFactors.Factorization
open Monoid.Coprod
variable {G:Type} [Group G] (d:Factorization G)

/-- Two freely independent factors form a retract. This only requires
the universal property of the indexed and binary free products. -/
theorem onto_pair {i j:d.I} (distinct:i≠j) :
    ∃p:G→*(d.F i ∗ d.F j),Function.Surjective p := by
  classical
  let f (k:d.I) : d.F k→*(d.F i ∗ d.F j) :=
    if e:k=i then e.symm ▸ (inl:d.F i→*(d.F i ∗ d.F j)) else
      if e:k=j then e.symm ▸ (inr:d.F j→*(d.F i ∗ d.F j)) else 1
  let π := (Monoid.CoprodI.lift f).comp d.iso.symm.toMonoidHom
  let section_ := lift (d.iso.toMonoidHom.comp (Monoid.CoprodI.of (i:=i)))
    (d.iso.toMonoidHom.comp (Monoid.CoprodI.of (i:=j)))
  have split : π.comp section_=MonoidHom.id _ := by
    apply hom_ext
    · ext x
      change Monoid.CoprodI.lift f (d.iso.symm (d.iso (Monoid.CoprodI.of x)))=inl x
      simp [Monoid.CoprodI.lift_of,f]
    · ext x
      change Monoid.CoprodI.lift f (d.iso.symm (d.iso (Monoid.CoprodI.of x)))=inr x
      simp [Monoid.CoprodI.lift_of,f,distinct.symm]
  exact ⟨π,fun y=>⟨section_ y,DFunLike.congr_fun split y⟩⟩

end WellNestedWordProblem.ResidualFreeFactors.Factorization
#print axioms WellNestedWordProblem.ResidualFreeFactors.Factorization.onto_pair
