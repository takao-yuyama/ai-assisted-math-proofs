import WNGeometryTwoHeadedBetween
import WellNestedWordProblem.MalnormalSpecialQuotients.TripleProductSeparation

/-! Once the short outer factors have been excluded, the deep
join cannot introduce a specified point into a four-factor product. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T→G}

theorem no_new_two_headed_product (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (H I A B A' B' : Subgroup G) (a : A'≤A) (b : B'≤B) (aI : A⊓B≤A') (bI : A⊓B≤B')
    (first : JunctionBound m H I K) (second : JunctionBound m I A K)
    (turns : ∀ i, JunctionBound m (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B i)
      (WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B (i+1)) K)
    (g : G) (R : ℕ) (large : max (K+2*C) ((wordDistance m).d 1 g+K+C)≤R)
    (deep : DeepOutsideIntersection m A B A' B' R)
    (outer : ∀ h∈H, ∀ i∈I, ∀ x∈A, ∀ y∈B, ∀ z∈A'⊔B', h*(i*(x*z*y))=g →
        (R<(wordDistance m).d 1 h) ∧ (R<(wordDistance m).d 1 i) ∧
        (R<(wordDistance m).d 1 x) ∧ (R<(wordDistance m).d 1 y)) :
    ∀ h∈H, ∀ i∈I, ∀ x∈A, ∀ y∈B, ∀ z∈A'⊔B', h*(i*(x*z*y))≠g := by
  let D := wordDistance m
  intro h hh i hi x hx y hy z hz alleged
  obtain ⟨l,v,read,hH,hI,allow,corners⟩ := normalized_two_headed_between m H I A B A' B' a b aI bI
    K first second turns hh hi ⟨x,hx,y,hy,⟨z,hz⟩,rfl⟩
  let n := 2*l+4
  let p := orderedPrefix v
  obtain ⟨w,inA,inB,write⟩ := two_headed_between_factors A B A' B' l v allow
  have eq : p n=g := read.trans alleged
  have tested := outer _ hH _ hI _ inA _ inB w.val w.property (write.trans eq)
  have allLong (j : ℕ) (hj : j<n) : R<D.d 1 (v j) := by
    by_cases atH : j=0
    · rw [atH]; exact tested.1
    by_cases atI : j=1
    · rw [atI]; exact tested.2.1
    by_cases atA : j=2
    · rw [atA]; exact tested.2.2.1
    by_cases atB : j=2*l+3
    · rw [atB]; exact tested.2.2.2
    let k := j-2
    have positive : k≠0 := by dsimp [k]; omega
    have end_ : k≠2*l+1 := by dsimp [k]; omega
    have small : k<2*l+2 := by dsimp [k,n] at *; omega
    have twice : k+2=j := by dsimp [k]; omega
    have mem := allow k small
    rw [twice] at mem
    have mid : v j∈WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A' B' k ∧
        v j∉WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup A B (k+1) := by
      simpa [allowedBetween,positive,end_] using mem
    have use : v j∈A' ∨ v j∈B' := by
      by_cases even : k%2=0
      · exact .inl (by simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using mid.1)
      · exact .inr (by simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using mid.1)
    have notCommon : v j∉A⊓B := by
      intro both
      apply mid.2
      by_cases even : (k+1)%2=0
      · simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using both.1
      · simpa [WellNestedWordProblem.Geometry.Quasiconvex.alternatingGroup,even] using both.2
    exact deep _ use notCommon
  have edge (j : ℕ) : D.d (p j) (p (j+1))=D.d 1 (v j) := by
    have move := MullerSchupp.CenterGeometry.dist_translate m.norm (p j) 1 (v j)
    change D.d (p j*1) (p (j+1))=D.d 1 (v j) at move
    rwa [mul_one] at move
  have long (j : ℕ) (hj : j<n) : K+2*C<D.d (p j) (p (j+1)) := by
    rw [edge j]
    exact ((Nat.le_max_left ..).trans large).trans_lt (allLong j hj)
  have positive : 0<n := by dsimp [n]; omega
  have upper := uniform_link_length_le C K hyp p n corners long 0 positive
  rw [eq,edge 0] at upper
  change D.d 1 (v 0)≤D.d 1 g+K+C at upper
  exact (Nat.not_lt_of_ge (upper.trans ((Nat.le_max_right ..).trans large))) tested.1

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.no_new_two_headed_product
