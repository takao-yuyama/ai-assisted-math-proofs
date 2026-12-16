import WNExtensionGrowth
import WNPlaneCommensurator

/-! Transfer along a homomorphism from a group with a well-nested word
problem. The kernel is tested on arbitrary finitely generated embedded
groups, so the condition pulls back through subgroup inclusions. -/
namespace WellNestedWordProblem.ElementaryTransfer
open PolynomialGrowth WNPlane WellNestedWordProblem.LocalGrowth
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance

def Small {G Q : Type} [Group G] [Group Q] (f : G→*Q) : Prop :=
  ∀ (J : Type) [Group J] [Group.FG J] (i : J→*G), Function.Injective i →
    (∀ x,f (i x)=1) → HasPolynomialGrowth J

def Controls (Q : Type) [Group Q] : Prop :=
  ∀ (G T : Type) [Group G] (ev : T→G) (_m : Marking ev),
    WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} →
    ∀ f : G→*Q, Small f → HasPolynomialGrowth G

theorem of_polynomial {Q : Type} [Group Q] (pg : HasPolynomialGrowth Q) : Controls Q := by
  classical
  intro G T _ ev m wp f small
  apply WellNestedWordProblem.ExtensionGrowth.growth m wp f _ pg
  apply locally_polynomial_of_fg
  intro H sub fg
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr fg
  exact small H H.subtype H.subtype_injective (fun x => sub x.property)

theorem of_injection {A B : Type} [Group A] [Group B] (i : A→*B) (hi : Function.Injective i)
    (h : Controls B) : Controls A := by
  intro G T _ ev m wp f small
  apply h G T ev m wp (i.comp f)
  intro J _ _ j inj kill
  exact small J j inj (fun x => hi ((kill x).trans i.map_one.symm))

theorem of_local {Q : Type} [Group Q] (localPieces : ∀ J : Subgroup Q,J.FG → Controls J) :
    Controls Q := by
  intro G T _ ev m wp f small
  let _ : Group.FG G := fg_of_marking m
  have fg : f.range.FG := (Group.fg_iff_subgroup_fg f.range).mp inferInstance
  apply localPieces f.range fg G T ev m wp f.rangeRestrict
  intro J _ _ j inj kill
  exact small J j inj (fun x => congrArg Subtype.val (kill x))

theorem of_finite (Q : Type) [Group Q] [Finite Q] : Controls Q :=
  of_polynomial OMA.finite_case.1

theorem of_abelian (Q : Type) [Group Q] [IsMulCommutative Q] : Controls Q := by
  apply of_local
  intro J fg
  let _ : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr fg
  exact of_polynomial ((PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent J).mpr (Group.IsNilpotent.isVirtuallyNilpotent inferInstance))

theorem extension {A Q : Type} [Group A] [Group Q] (π : A→*Q)
    (kernel : Controls π.ker) (base : Controls Q) : Controls A := by
  intro G T _ ev m wp f small
  apply base G T ev m wp (π.comp f)
  intro J _ _ i inj kill
  obtain ⟨U,v,⟨mv⟩⟩ := fg_marking J
  have wj := subgroup_word_problem m mv.letters mv.all i inj i.map_one i.map_mul wp (val := v)
  let g : J→*π.ker := (f.comp i).codRestrict π.ker kill
  apply kernel J U v mv wj g
  intro K _ _ k kinj trivial
  apply small K (i.comp k) (inj.comp kinj)
  intro x
  exact congrArg Subtype.val (trivial x)

theorem self_growth {G T : Type} [Group G] {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (h : Controls G) :
    HasPolynomialGrowth G := by
  apply h G T ev m wp (MonoidHom.id G)
  intro J _ _ j inj kill
  have e (x : J) : x=1 := inj ((kill x).trans j.map_one.symm)
  let _ : Subsingleton J := ⟨fun a b => (e a).trans (e b).symm⟩
  exact OMA.finite_case.1

#print axioms extension
#print axioms self_growth
end WellNestedWordProblem.ElementaryTransfer
