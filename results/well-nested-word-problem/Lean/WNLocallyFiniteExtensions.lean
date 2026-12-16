import WNFreeIndex
import WNEqualizer
import WNPlaneNilpotent

/-! Complete classification for extensions of virtually free groups by
locally finite groups. The kernel can be infinitely generated. -/
namespace WellNestedWordProblem.LocallyFiniteExtensions
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)
attribute [local instance] WNPlane.projectInstance
variable {G Q T : Type} [Group G] [Group Q]

private theorem free_section {F H : Type} [Group F] [Group H] [IsFreeGroup H]
    (p : F→*H) (sur : Function.Surjective p) : ∃ s : H→*F, Function.LeftInverse p s := by
  classical
  choose lift good using fun i : IsFreeGroup.Generators H => sur (IsFreeGroup.of i)
  let s := IsFreeGroup.lift lift
  have eq : p.comp s=MonoidHom.id H := IsFreeGroup.ext_hom (fun i => by simpa [s] using good i)
  exact ⟨s,fun h => DFunLike.congr_fun eq h⟩

theorem finite_kernel {π : G→*Q} (H : Subgroup G) [H.FiniteIndex]
    (pure : ∀x∈H,π x=1 → x=1) : Finite π.ker := by
  let score (x : π.ker) : G⧸H := ↑(x:G)
  apply Finite.of_injective score
  intro x y he
  have inH : (x:G)⁻¹*y∈H := QuotientGroup.eq.mp he
  have unit := pure _ inH (by simp [show π x.val=1 from x.property,show π y.val=1 from y.property])
  exact Subtype.ext (inv_mul_eq_one.mp unit)

theorem necessary {ev : T→G} (m : Marking ev) (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (π : G→*Q) (sur : Function.Surjective π)
    (loc : ∀ J : Subgroup G,J≤π.ker → J.FG → Finite J) (quot : IsVirtuallyFree Q) :
    IsVirtuallyFree G ∧ Finite π.ker := by
  classical
  let _ := WNPlane.fg_of_marking m
  obtain ⟨H,idx,free⟩ := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup Q).mp quot
  let F := H.comap π
  let p : F→*H := (π.comp F.subtype).codRestrict H (fun x => x.property)
  have surp : Function.Surjective p := by
    intro h; obtain ⟨x,hx⟩ := sur h.val
    exact ⟨⟨x,by change π x∈H; rw [hx]; exact h.property⟩,Subtype.ext hx⟩
  obtain ⟨s,section_⟩ := free_section p surp
  let f := F.subtype
  let g := F.subtype.comp (s.comp p)
  have discrepancy : WellNestedWordProblem.Equalizer.discrepancy f g≤π.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    change π ((x:G)⁻¹*((s (p x) : F):G))=1
    have restored : π ((s (p x) : F):G)=π x.val := congrArg Subtype.val (section_ (p x))
    simp [restored]
  have _ : F.FiniteIndex := inferInstanceAs (H.comap π).FiniteIndex
  have small := WellNestedWordProblem.Equalizer.finite_index_equalizer m wp f g (fun J sub fg => loc J (sub.trans discrepancy) fg)
  have equals : f.eqLocus g=s.range := by
    apply le_antisymm
    · intro x (hx : f x=g x)
      exact ⟨p x,Subtype.ext hx.symm⟩
    · rintro _ ⟨h,rfl⟩
      change ((s h : F):G)=((s (p (s h)) : F):G)
      rw [section_]
  have sri : s.range.FiniteIndex := equals ▸ small
  let J := s.range.map F.subtype
  have _ : J.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero sri.index_ne_zero F.index_ne_zero_of_finite
  have sj : IsFreeGroup J := by
    let e := (MonoidHom.ofInjective section_.injective).trans (s.range.equivMapOfInjective F.subtype F.subtype_injective)
    exact IsFreeGroup.ofMulEquiv e
  refine ⟨(WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr ⟨J,inferInstance,sj⟩, finite_kernel J ?_⟩
  rintro _ ⟨y,⟨h,rfl⟩,rfl⟩ unit
  have one : p (s h)=1 := Subtype.ext unit
  rw [section_] at one
  subst h
  simp

theorem classification {ev : T→G} (m : Marking ev) (π : G→*Q) (sur : Function.Surjective π)
    (loc : ∀ J : Subgroup G,J≤π.ker → J.FG → Finite J) (quot : IsVirtuallyFree Q) :
    WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ IsVirtuallyFree G :=
  ⟨fun wp => (necessary m wp π sur loc quot).1,fun vf => WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m vf⟩

theorem finite_by_virtually_free (π : G→*Q) (sur : Function.Surjective π) [Finite π.ker]
    (quot : IsVirtuallyFree Q) : IsVirtuallyFree G := by
  classical
  obtain ⟨H,idx,free⟩ := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup Q).mp quot
  let F := H.comap π
  let _ : F.FiniteIndex := inferInstanceAs (H.comap π).FiniteIndex
  let p : F→*H := (π.comp F.subtype).codRestrict H (fun x => x.property)
  have surp : Function.Surjective p := by
    intro h; obtain ⟨x,hx⟩ := sur h.val
    exact ⟨⟨x,by change π x∈H; rw [hx]; exact h.property⟩,Subtype.ext hx⟩
  obtain ⟨s,sec⟩ := free_section p surp
  have _ : Finite p.ker := Finite.of_injective
    (fun x : p.ker => (⟨x.val.val,congrArg Subtype.val (show p x.val=1 from x.property)⟩ : π.ker))
    (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => (z:G)) h)))
  let _ : Finite (F⧸s.range) := Finite.of_surjective (fun k : p.ker => (↑(k:F) : F⧸s.range)) (by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    let k := x*(s (p x))⁻¹
    refine ⟨⟨k,by change p (x*(s (p x))⁻¹)=1; simp [sec _]⟩,?_⟩
    apply QuotientGroup.eq.mpr
    exact ⟨p x,by simp [k,mul_assoc]⟩)
  have _ : s.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have freeRange : IsFreeGroup s.range := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective sec.injective)
  exact WNPlane.finite_index_extension F ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup F).mpr ⟨_,inferInstance,freeRange⟩)

theorem iff_finite_kernel {ev : T→G} (m : Marking ev) (π : G→*Q) (sur : Function.Surjective π)
    (loc : ∀ J : Subgroup G,J≤π.ker → J.FG → Finite J) (quot : IsVirtuallyFree Q) :
    WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ Finite π.ker :=
  ⟨fun wp => (necessary m wp π sur loc quot).2,
    fun _ => WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m (finite_by_virtually_free π sur quot)⟩

#print axioms iff_finite_kernel
#print axioms necessary
#print axioms classification
end WellNestedWordProblem.LocallyFiniteExtensions
