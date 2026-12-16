import WellNestedWordProblem.CubicalGeometry.SchreierCompletion
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.GroupAction.Quotient
import WNGeometryPeripheralSeparation

/-! Finite Schreier covers separate arbitrary finite lists of unwanted
cosets from a finitely generated subgroup of a free vertex group. -/
namespace WellNestedWordProblem.CubicalGeometry.Schreier
variable {G:Type} [Group G]

theorem free_cover [IsFreeGroup G] (P:Type) (ρ:G→*Equiv.Perm P) (x:P) (tests:Finset G) :
    ∃(B:Finset P) (v:B) (ψ:G→*Equiv.Perm B),v.val=x ∧ ∀g∈tests,(ψ g v).val=ρ g x := by
  classical
  let f := IsFreeGroup.toFreeGroup G
  obtain ⟨B,v,π,old,hit⟩ := finite_cover (ρ.comp f.symm.toMonoidHom) x (tests.image f)
  exact ⟨B,v,π.comp f.toMonoidHom,old,fun g hg=>by simpa using hit (f g) (Finset.mem_image_of_mem f hg)⟩

theorem separate [IsFreeGroup G] (H:Subgroup G) (fg:H.FG) (bad:Finset G) (apart:∀g∈bad,g∉H) :
    ∃(P:Type) (_:Fintype P) (ρ:G→*Equiv.Perm P) (v:P),
      (∀g∈H,ρ g v=v) ∧ (∀g∈bad,ρ g v≠v) := by
  classical
  obtain ⟨done,gen⟩ := fg
  let act := MulAction.toPermHom G (G⧸H)
  let x:G⧸H := (1:G)
  obtain ⟨B,v,π,point,faith⟩ := free_cover _ act x (done∪bad)
  have test (g:G) (mem:g∈done∪bad) : π g v=v ↔ g∈H := by
    have proj : (π g v).val=QuotientGroup.mk g := by
      rw [faith _ mem]
      change g • ((1:G):G⧸H)=_
      rw [MulAction.Quotient.smul_coe]; simp
    constructor
    · intro h
      have q : ((1:G):G⧸H)=QuotientGroup.mk g := point.symm.trans ((congrArg Subtype.val h).symm.trans proj)
      simpa using QuotientGroup.eq.mp q
    · intro h
      apply Subtype.ext
      rw [proj,point]
      exact (QuotientGroup.eq.mpr (by simpa using h : (1:G)⁻¹*g∈H)).symm
  let stab := (MulAction.stabilizer (Equiv.Perm B) v).comap π
  have contains : H≤stab := by
    rw [←gen,Subgroup.closure_le]
    intro g hg
    exact (test g (Finset.mem_union_left _ hg)).mpr (gen ▸ Subgroup.subset_closure hg)
  refine ⟨B,inferInstance,π,v,fun g hg=>contains hg,?_⟩
  intro g hg h
  exact apart g hg ((test g (Finset.mem_union_right _ hg)).mp h)

theorem separable [IsFreeGroup G] (H:Subgroup G) (fg:H.FG) (bad:Finset G) (apart:∀g∈bad,g∉H) :
    ∃L:Subgroup G,L.FiniteIndex ∧ H≤L ∧ ∀g∈bad,g∉L := by
  obtain ⟨P,fin,ρ,v,keep,miss⟩ := separate H fg bad apart
  let _ : Fintype P := fin
  exact ⟨(MulAction.stabilizer (Equiv.Perm P) v).comap ρ,inferInstance,fun _ hg=>keep _ hg,miss⟩

theorem free_residually_finite [IsFreeGroup G] : Group.ResiduallyFinite G := by
  apply Group.residuallyFinite_iff_exists_finiteIndex.mpr
  intro g ne
  classical
  obtain ⟨K,hK,_,skip⟩ := separable (⊥:Subgroup G) (show (⊥:Subgroup G).FG from ⟨∅,by simp⟩) {g} (by simpa using ne)
  exact ⟨K,hK,skip g (by simp)⟩

theorem virtually_free_residually_finite (F:Subgroup G) [F.FiniteIndex] [IsFreeGroup F] :
    Group.ResiduallyFinite G := by
  let _ : Group.ResiduallyFinite F := free_residually_finite
  exact WellNestedWordProblem.Geometry.PeripheralSeparation.finite_extension F

#print axioms separable
#print axioms virtually_free_residually_finite
end WellNestedWordProblem.CubicalGeometry.Schreier
