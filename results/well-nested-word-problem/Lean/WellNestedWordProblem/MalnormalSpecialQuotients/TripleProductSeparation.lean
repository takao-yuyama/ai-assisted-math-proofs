import WNGeometryHeadedBetween
import WellNestedWordProblem.MalnormalSpecialQuotients.TripleProductOuterTests
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexLocalModel

/-! Three-factor separability over a hyperbolic group with
quasiconvex subgroup separability. The short factors are handled
by finitely many double-product tests. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G}

/-- A sufficiently deep intermediate product cannot introduce
a given point when all of its short outer factors have been excluded. -/
theorem no_new_headed_product (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (H A B A' B' : Subgroup G) (a : A'≤A) (b : B'≤B) (aI : A⊓B≤A') (bI : A⊓B≤B')
    (firstTurn : JunctionBound m H A K)
    (turns : ∀ i, JunctionBound m (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B i) (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B (i+1)) K)
    (g : G) (R : ℕ) (large : max (K+2*C) ((wordDistance m).d 1 g+K+C) ≤ R)
    (deep : DeepOutsideIntersection m A B A' B' R)
    (outer : ∀ h∈H, ∀ x∈A, ∀ y∈B, ∀ z∈A'⊔B', h*(x*z*y)=g →
      (R < (wordDistance m).d 1 h) ∧ (R < (wordDistance m).d 1 x) ∧ (R < (wordDistance m).d 1 y)) :
    ∀ h∈H, ∀ x∈A, ∀ y∈B, ∀ z∈A'⊔B', h*(x*z*y)≠g := by
  let D := wordDistance m
  intro h hh x hx y hy z hz alleged
  obtain ⟨l,v,read,first,allow,corners⟩ :=
    normalized_headed_between m H A B A' B' a b aI bI K firstTurn turns hh
      ⟨x,hx,y,hy,⟨z,hz⟩,rfl⟩
  let n := 2*l+3
  let p := orderedPrefix v
  obtain ⟨w,second,last,write⟩ := headed_between_factors A B A' B' l v allow
  have eq : p n=g := read.trans alleged
  have tested := outer _ first _ second _ last w.val w.property (write.trans eq)
  have allLong (i : ℕ) (hi : i<n) : R < D.d 1 (v i) := by
    by_cases head : i=0
    · rw [head]; exact tested.1
    by_cases next : i=1
    · rw [next]; exact tested.2.1
    by_cases atEnd : i=2*l+2
    · rw [atEnd]; exact tested.2.2
    let j := i-1
    have pos : j≠0 := by dsimp [j]; omega
    have end_ : j≠2*l+1 := by dsimp [j]; omega
    have jBound : j < 2*l+2 := by dsimp [j,n] at *; omega
    have jplus : j+1=i := by dsimp [j]; omega
    have mem := allow j jBound
    rw [jplus] at mem
    have mid : v i∈WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A' B' j ∧ v i∉WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B (j+1) := by
      simpa [allowedBetween,pos,end_] using mem
    have use : v i∈A' ∨ v i∈B' := by
      by_cases even : j%2=0
      · exact .inl (by simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using mid.1)
      · exact .inr (by simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using mid.1)
    have notCommon : v i∉A⊓B := by
      intro both
      apply mid.2
      by_cases even : (j+1)%2=0
      · simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using both.1
      · simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using both.2
    exact deep _ use notCommon
  have edge (i : ℕ) : D.d (p i) (p (i+1))=D.d 1 (v i) := by
    have tr := MullerSchupp.CenterGeometry.dist_translate m.norm (p i) 1 (v i)
    change D.d (p i*1) (p (i+1))=D.d 1 (v i) at tr
    rwa [mul_one] at tr
  have long (i : ℕ) (hi : i<n) : K+2*C < D.d (p i) (p (i+1)) := by
    rw [edge i]
    exact ((Nat.le_max_left ..).trans large).trans_lt (allLong i hi)
  have positive : 0 < n := by dsimp [n]; omega
  have upper := uniform_link_length_le C K hyp p n corners long 0 positive
  rw [eq,edge 0] at upper
  change D.d 1 (v 0) ≤ D.d 1 g+K+C at upper
  have compare : D.d 1 g+K+C≤R := (Nat.le_max_right ..).trans large
  exact (Nat.not_lt_of_ge (upper.trans compare)) tested.1

/-- Three quasiconvex subgroup factors are separable in a hyperbolic
group with quasiconvex subgroup separability. -/
theorem triple_product_separable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (qsep : QuasiconvexSubgroupSeparability m) (H A B : Subgroup G) {L P Q : ℕ}
    (qH : IsQuasiconvex m H L) (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q) :
    SubsetSeparable ((H : Set G)*((A : Set G)*(B : Set G))) := by
  intro g outside
  obtain ⟨J,ab⟩ := alternating_junction_bound m C hyp A B qA qB
  obtain ⟨E,ha⟩ := bounded_cancellation_of_nearest_intersection m C hyp H A qH qA
  let K := max E J
  have turns (i : ℕ) : JunctionBound m (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B i) (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B (i+1)) K :=
    (ab i).mono (Nat.le_max_right ..)
  have head : JunctionBound m H A K :=
    JunctionBound.mono (m := m) (H := H) (J := A) ha (Nat.le_max_left ..)
  let R := max (K+2*C) ((wordDistance m).d 1 g+K+C)
  have left := double_product_separable m C hyp qsep H A qH qA
  have right := double_product_separable m C hyp qsep A B qA qB
  have mid := middle_translate_of_double_product_separable m C hyp qsep H B qH qB
  obtain ⟨N,exclude⟩ := exclude_short_outer_factors m H A B R left right mid g outside
  have sep := separates_subgroup_intersection (qsep A P qA) (qsep B Q qB)
  obtain ⟨U,idx,inc,small,deep,W,qS⟩ :=
    deep_refinement_with_quasiconvex_join m C K R hyp A B qA qB turns sep N
  let _ : U.FiniteIndex := idx
  let _ := intersection_refinement_finiteIndex A U
  let _ := intersection_refinement_finiteIndex B U
  let A' := A⊓U
  let B' := B⊓U
  let S : Subgroup G := A'⊔B'
  have cover : S ≤ saturation (A⊓B) N := (sup_le (inf_le_right : A'≤U) (inf_le_right : B'≤U)).trans small
  have avoids := no_new_headed_product m C K hyp H A B A' B' inf_le_left inf_le_left
    (le_inf inf_le_left inc) (le_inf inf_le_right inc) head turns g R le_rfl deep
    (fun h hh a ha b hb z hz => exclude h hh a ha b hb z (cover hz))
  apply separate_with_finite_coset_products (H : Set G) A B A' B' S le_sup_left le_sup_right g
  intro a ha b hb
  have sep_a := middle_translate_of_double_product_separable m C hyp qsep H S qH qS a
  have local_ : SubsetSeparable ((H : Set G)*(({a} : Set G)*(S : Set G)*({b} : Set G))) := by
    simpa only [Set.singleton_one,one_mul,mul_assoc] using sep_a.translate 1 b
  apply local_ g
  intro inside
  obtain ⟨h,hh,u,hu,read⟩ := Set.mem_mul.mp inside
  obtain ⟨s,hs,b',hb',rfl⟩ := Set.mem_mul.mp hu
  obtain ⟨a',ha',t,ht,rfl⟩ := Set.mem_mul.mp hs
  have atA : a'=a := Set.mem_singleton_iff.mp ha'
  have atB : b'=b := Set.mem_singleton_iff.mp hb'
  subst a'
  subst b'
  exact avoids h hh a ha b hb t ht read

theorem triple_product_separable_in_special_group (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (model : FiniteSpecialModel G)
    (H A B : Subgroup G) {L P Q : ℕ}
    (qH : IsQuasiconvex m H L) (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q) :
    SubsetSeparable ((H : Set G)*((A : Set G)*(B : Set G))) :=
  triple_product_separable m C hyp
    (fun S W qs => (quasiconvex_special_subgroup m model C W hyp S qs).2) H A B qH qA qB

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.triple_product_separable
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.triple_product_separable_in_special_group
