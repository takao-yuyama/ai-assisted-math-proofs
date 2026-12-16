import WNPlaneTreeGeneratedAction
import WNPlaneCommensurator
import WNGroupClassification
import TALClassification
import Mathlib.GroupTheory.CoprodI

/-! In a torsion-free virtually free group the finite stabilizers of
the actual Muller--Schupp tree are trivial. A non-virtually-free group
therefore has a non-virtually-free factor in every free product
decomposition of a torsion-free subgroup of finite index. -/
namespace WNPlane.FreeFactors
open MullerSchupp.GroupTree
open MullerSchupp.FreeWordProblem (FreeOn Signed letter)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G V I:Type} [Group G]

def Fix {t:Rooted V} (a:Action G V t) (v:V) : Subgroup G where
  carrier := {g | a.act g v=v}
  one_mem' := a.unit v
  mul_mem' {g h} hg hh := (a.mul g h v).trans (by change a.act h v=v at hh; rw [hh]; exact hg)
  inv_mem' {g} hg := by
    have e := a.mul g⁻¹ g v
    change a.act (g⁻¹*g) v=_ at e
    rw [inv_mul_cancel] at e
    have one : a.act 1 v=v := a.unit v
    change a.act g v=v at hg
    rw [one,hg] at e
    exact e.symm

theorem free_of_torsionfree_action {t:Rooted V} (a:Action G V t) (no:NoInversion a) (finite:FiniteStabilizers a)
    (nt:∀g:G,IsOfFinOrder g→ g=1) : IsFreeGroup G := by
  classical
  have fr : VertexFree a := by
    intro g v fix
    obtain ⟨s,all⟩ := finite v
    let S := Fix a v
    have fS : (S:Set G).Finite := s.finite_toSet.subset (fun g h => all g h)
    let _ : Finite S := fS.to_subtype
    let x:S := ⟨g,fix⟩
    obtain ⟨n,pos,eq⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
    exact nt g (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩)
  obtain ⟨B,b,good,full⟩ := MullerSchupp.GroupTree.free_action_basis fr no
  let p := FreeGroup.lift (fun i => (b i)⁻¹)
  have sur : Function.Surjective p := by
    intro g
    obtain ⟨w,e⟩ := full g
    exact ⟨FreeGroup.mk w,(WellNestedWordProblem.FreeIndex.lift_eval b w).trans e⟩
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective p ⟨WellNestedWordProblem.FreeIndex.injective_of_free good,sur⟩)

theorem free_of_virtually_free [Group.FG G] (nt:∀g:G,IsOfFinOrder g→ g=1)
    (vf:∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) : IsFreeGroup G := by
  obtain ⟨_,_,⟨m⟩⟩ := fg_marking G
  let mk := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize m
  have cf := (TreeAdjoiningLanguages.Classification.isTAL_iff_isContextFree mk).mp ((TreeAdjoiningLanguages.Classification.isTAL_iff_isVirtuallyFree mk).mpr ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr vf))
  obtain ⟨V,t,act,no,_,fin⟩ := MullerSchupp.Action.no_inversion_tree mk cf
  exact free_of_torsionfree_action act no fin nt

theorem factor_fg (F:I→Type) [∀i,Group (F i)] [Group.FG (Monoid.CoprodI F)] (i:I) : Group.FG (F i) := by
  classical
  let p := Monoid.CoprodI.lift (Pi.mulSingle i (MonoidHom.id (F i)))
  exact Group.fg_of_surjective (f:=p) (Monoid.CoprodI.of_leftInverse i).surjective

theorem nonfree_factor (F:I→Type) [∀i,Group (F i)] (H:Subgroup G) [H.FiniteIndex] [Group.FG H]
    (e:Monoid.CoprodI F≃*H) (nt:∀x∈H,IsOfFinOrder x→x=1)
    (bad:¬∃L:Subgroup G,L.FiniteIndex ∧ IsFreeGroup L) :
    ∃i:I,Group.FG (F i) ∧ ¬∃L:Subgroup (F i),L.FiniteIndex ∧ IsFreeGroup L := by
  classical
  let _ : Group.FG (Monoid.CoprodI F) := Group.fg_of_surjective (f:=e.symm.toMonoidHom) e.symm.surjective
  by_contra! all
  have fr (i:I) : IsFreeGroup (F i) := by
    let _ := factor_fg F i
    apply free_of_virtually_free _ (all i ‹_›)
    intro x order
    let p := e.toMonoidHom.comp (Monoid.CoprodI.of (M:=F) (i:=i))
    have absolute : Function.Injective p := e.injective.comp (Monoid.CoprodI.of_injective i)
    obtain ⟨n,pos,eq⟩ := order.exists_pow_eq_one
    have pp : (p x:G)^n=1 := by
      change (H.subtype (p x))^n=1
      rw [←map_pow,←map_pow,eq,map_one,map_one]
    exact absolute (Subtype.ext ((nt (p x) (p x).property (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,pp⟩)).trans (congrArg Subtype.val p.map_one).symm))
  let _ : ∀i,IsFreeGroup (F i) := fr
  exact bad ⟨H,inferInstance,IsFreeGroup.ofMulEquiv e⟩

#print axioms free_of_virtually_free
#print axioms nonfree_factor
end WNPlane.FreeFactors
