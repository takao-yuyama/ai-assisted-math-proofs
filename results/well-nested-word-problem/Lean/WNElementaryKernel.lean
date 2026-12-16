import WNElementaryDefinition
import WNLocallyFiniteExtensions
import WNPlaneCyclicIndex
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Elementary amenable kernels of maps with an infinite-order image are
locally finite in a group with a well-nested word problem. This gives
the classification for all elementary amenable-by-virtually free groups. -/
namespace WellNestedWordProblem.ElementaryKernel
open WellNestedWordProblem.ElementaryAmenable WNPlane TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {G T Q : Type} [Group G] [Group Q]

private theorem pull_live {A B : Type} [Group A] [Group B] (f : A→*B) (a : A)
    (h : ¬IsOfFinOrder (f a)) : ¬IsOfFinOrder a := by
  intro fin
  obtain ⟨n,pos,unit⟩ := fin.exists_pow_eq_one
  exact h (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [←map_pow,unit,map_one]⟩)

theorem locally_finite {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (π : G→*Q)
    (kernel : Elementary π.ker) (g : G) (live : ¬IsOfFinOrder (π g))
    (J : Subgroup G) (sub : J≤π.ker) (fg : J.FG) : Finite J := by
  classical
  let K := J⊔Subgroup.zpowers g
  have fgK : K.FG := fg.sup ⟨{g},by simp [Subgroup.zpowers_eq_closure]⟩
  let _ : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr fgK
  let v : K→*Q := π.comp K.subtype
  have image : v.range≤Subgroup.zpowers (π g) := by
    have inc : K≤(Subgroup.zpowers (π g)).comap π := sup_le
      (fun x hx => by change π x∈Subgroup.zpowers (π g); rw [show π x=1 from sub hx]; exact Subgroup.one_mem _)
      (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _))
    rintro _ ⟨k,rfl⟩
    exact inc k.property
  have e : Elementary K := by
    apply Elementary.extension v.rangeRestrict v.rangeRestrict_surjective
    · let emb : v.rangeRestrict.ker→*π.ker :=
        (K.subtype.comp v.rangeRestrict.ker.subtype).codRestrict π.ker
          (fun x => congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
      exact embedding kernel emb (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.val) h)))
    · exact embedding (.abelian (Subgroup.zpowers (π g))) (Subgroup.inclusion image) (Subgroup.inclusion_injective image)
  obtain ⟨U,u,⟨mu⟩⟩ := fg_marking K
  have wh := subgroup_word_problem m mu.letters mu.all K.subtype K.subtype_injective
    K.subtype.map_one K.subtype.map_mul wp (val:=u)
  let _ := virtually_cyclic mu wh e
  let t : K := ⟨g,(show Subgroup.zpowers g≤K from le_sup_right) (Subgroup.mem_zpowers _)⟩
  let _ := finite_index_of_infinite_axis t (pull_live v t live)
  let _ : Finite v.ker := WellNestedWordProblem.LocallyFiniteExtensions.finite_kernel (Subgroup.zpowers t) (by
    rintro _ ⟨n,rfl⟩ kill
    have zero := orderOf_dvd_iff_zpow_eq_one.mpr (show (π g)^n=1 by simpa [v,t] using kill)
    rw [orderOf_eq_zero_iff.mpr live] at zero
    have eq : n=0 := by simpa using zero
    simp [eq])
  let j : J→v.ker := fun x => ⟨⟨x.val,(show J≤K from le_sup_left) x.property⟩,sub x.property⟩
  exact Finite.of_injective j (fun x y h => Subtype.ext (congrArg (fun z : v.ker => (z.val:G)) h))

private theorem finite_or_live (π : G→*Q) (sur : Function.Surjective π)
    (free : ∃ H : Subgroup Q,H.FiniteIndex ∧ IsFreeGroup H) :
    Finite Q ∨ ∃ g,¬IsOfFinOrder (π g) := by
  classical
  by_cases h : ∃g,¬IsOfFinOrder (π g)
  · exact Or.inr h
  left
  obtain ⟨H,idx,fr⟩ := free
  let e := IsFreeGroup.mulEquiv H
  have trivial (b : H) : b=1 := by
    obtain ⟨a,ha⟩ := sur (b:Q)
    have tor := Classical.not_not.mp (fun no => h ⟨a,no⟩)
    rw [ha] at tor
    obtain ⟨n,pos,one⟩ := tor.exists_pow_eq_one
    have hi : IsOfFinOrder (e.symm b) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by
      rw [←map_pow,show b^n=1 from Subtype.ext one,map_one]⟩
    exact e.symm.injective ((isOfFinOrder_iff_eq_one _).mp hi |>.trans e.symm.map_one.symm)
  let _ : Subsingleton H := ⟨fun a b => (trivial a).trans (trivial b).symm⟩
  exact (Subgroup.finite_iff_finite_and_finiteIndex H).mpr ⟨inferInstance,idx⟩

theorem classification {ev : T→G} (m : Marking ev) (π : G→*Q) (sur : Function.Surjective π)
    (kernel : ElementaryAmenable π.ker) (free : ∃ H : Subgroup Q,H.FiniteIndex ∧ IsFreeGroup H) :
    WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  have e := (standard_iff _).mp kernel
  constructor
  · intro wp
    rcases finite_or_live π sur free with fin|⟨g,live⟩
    · let _ : Finite Q := fin
      exact ((WellNestedWordProblem.ElementaryAmenable.classification m (.extension π sur e (.finite Q))).1).mp wp
    · exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp ((WellNestedWordProblem.LocallyFiniteExtensions.classification m π sur
        (locally_finite m wp π e g live) ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mpr free)).mp wp)
  · exact fun fr => WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr fr)

theorem finite_kernel_of_infinite_quotient {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (π : G→*Q)
    (sur : Function.Surjective π) (kernel : ElementaryAmenable π.ker)
    (free : ∃ H : Subgroup Q,H.FiniteIndex ∧ IsFreeGroup H) [Infinite Q] : Finite π.ker := by
  obtain fin|⟨g,live⟩ := finite_or_live π sur free
  · exact (not_finite Q).elim
  · exact (WellNestedWordProblem.LocallyFiniteExtensions.necessary m wp π sur
      (locally_finite m wp π ((standard_iff _).mp kernel) g live) ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mpr free)).2

#print axioms finite_kernel_of_infinite_quotient
#print axioms locally_finite
#print axioms classification
end WellNestedWordProblem.ElementaryKernel
