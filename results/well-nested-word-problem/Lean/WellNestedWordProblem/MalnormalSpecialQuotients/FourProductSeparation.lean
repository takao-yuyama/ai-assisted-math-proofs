import WellNestedWordProblem.MalnormalSpecialQuotients.FourProductOuterTests
import WellNestedWordProblem.MalnormalSpecialQuotients.NoNewFourProduct

/-! Four quasiconvex factors are separable by replacing the last
two deep factors by their quasiconvex join and using the
three-product theorem. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T→G}

theorem four_product_separable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (qsep : QuasiconvexSubgroupSeparability m) (H I A B : Subgroup G) {L M P Q : ℕ}
    (qH : IsQuasiconvex m H L) (qI : IsQuasiconvex m I M)
    (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q) :
    SubsetSeparable ((H : Set G)*((I : Set G)*((A : Set G)*(B : Set G)))) := by
  intro g outside
  obtain ⟨J,ab⟩ := alternating_junction_bound m C hyp A B qA qB
  obtain ⟨E,hi⟩ := bounded_cancellation_of_nearest_intersection m C hyp H I qH qI
  obtain ⟨F,ia⟩ := bounded_cancellation_of_nearest_intersection m C hyp I A qI qA
  let K := max (max E F) J
  have first : JunctionBound m H I K :=
    fun h hh i hi_ short => (hi h hh i hi_ short).trans (Nat.add_le_add_left
      ((Nat.le_max_left E F).trans (Nat.le_max_left (max E F) J)) _)
  have second : JunctionBound m I A K :=
    fun i hi_ a ha short => (ia i hi_ a ha short).trans (Nat.add_le_add_left
      ((Nat.le_max_right E F).trans (Nat.le_max_left (max E F) J)) _)
  have turns (i : ℕ) : JunctionBound m (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B i)
      (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B (i+1)) K :=
    (ab i).mono (Nat.le_max_right ..)
  let R := max (K+2*C) ((wordDistance m).d 1 g+K+C)
  have left := triple_product_separable m C hyp qsep I A B qI qA qB
  have right := triple_product_separable m C hyp qsep H I A qH qI qA
  have inner₁ (i : G) : SubsetSeparable ((H : Set G)*(({i} : Set G)*((A : Set G)*(B : Set G)))) := by
    have p := triple_product_separable m C hyp qsep H
      (A.map (MulAut.conj i).toMonoidHom) (B.map (MulAut.conj i).toMonoidHom) qH
      (conjugate_subgroup m C hyp A qA i) (conjugate_subgroup m C hyp B qB i)
    rw [conjugate_product_moves_singleton i A B]
    simpa only [Set.singleton_one,one_mul,mul_assoc] using p.translate 1 i
  have inner₂ (a : G) : SubsetSeparable ((H : Set G)*((I : Set G)*(({a} : Set G)*(B : Set G)))) := by
    have p := triple_product_separable m C hyp qsep H I (B.map (MulAut.conj a).toMonoidHom) qH qI
      (conjugate_subgroup m C hyp B qB a)
    rw [conjugate_factor_moves_singleton a B]
    simpa only [Set.singleton_one,one_mul,mul_assoc] using p.translate 1 a
  obtain ⟨N,avoid⟩ := exclude_four_short_outer_factors m H I A B R left right inner₁ inner₂ g outside
  have intersectionSep := separates_subgroup_intersection (qsep A P qA) (qsep B Q qB)
  obtain ⟨U,idx,inc,small,deep,W,qS⟩ :=
    deep_refinement_with_quasiconvex_join m C K R hyp A B qA qB turns intersectionSep N
  let _ : U.FiniteIndex := idx
  let _ := intersection_refinement_finiteIndex A U
  let _ := intersection_refinement_finiteIndex B U
  let A' := A⊓U
  let B' := B⊓U
  let S : Subgroup G := A'⊔B'
  have cover : S ≤ saturation (A⊓B) N :=
    (sup_le (inf_le_right : A'≤U) (inf_le_right : B'≤U)).trans small
  have excludes := no_new_two_headed_product m C K hyp H I A B A' B' inf_le_left inf_le_left
    (le_inf inf_le_left inc) (le_inf inf_le_right inc) first second turns g R le_rfl deep
    (fun h hh i hi a ha b hb z hz => avoid h hh i hi a ha b hb z (cover hz))
  rw [←mul_assoc (H : Set G) (I : Set G)]
  apply separate_with_finite_coset_products ((H : Set G)*(I : Set G)) A B A' B' S
    le_sup_left le_sup_right g
  intro a ha b hb
  have sep := triple_product_separable m C hyp qsep H I
    (S.map (MulAut.conj a).toMonoidHom) qH qI (conjugate_subgroup m C hyp S qS a)
  have local_ : SubsetSeparable (((H : Set G)*(I : Set G))*(({a} : Set G)*(S : Set G)*({b} : Set G))) := by
    rw [conjugate_factor_moves_singleton a S]
    simpa only [Set.singleton_one,one_mul,mul_assoc,Set.singleton_mul_singleton] using sep.translate 1 (a*b)
  apply local_ g
  intro inside
  obtain ⟨t,ht,u,hu,read⟩ := Set.mem_mul.mp inside
  obtain ⟨h,hh,i,hi,rfl⟩ := Set.mem_mul.mp ht
  obtain ⟨v,hv,b',hb',rfl⟩ := Set.mem_mul.mp hu
  obtain ⟨a',ha',s,hs,rfl⟩ := Set.mem_mul.mp hv
  have sameA : a'=a := Set.mem_singleton_iff.mp ha'
  subst a'
  have sameB : b'=b := Set.mem_singleton_iff.mp hb'
  subst b'
  exact excludes h hh i hi a ha b hb s hs (by rw [←mul_assoc h]; exact read)

theorem four_product_separable_in_special_group (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (model : FiniteSpecialModel G)
    (H I A B : Subgroup G) {L M P Q : ℕ}
    (qH : IsQuasiconvex m H L) (qI : IsQuasiconvex m I M)
    (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q) :
    SubsetSeparable ((H : Set G)*((I : Set G)*((A : Set G)*(B : Set G)))) :=
  four_product_separable m C hyp
    (fun S W qs => (quasiconvex_special_subgroup m model C W hyp S qs).2) H I A B qH qI qA qB

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.four_product_separable
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.four_product_separable_in_special_group
