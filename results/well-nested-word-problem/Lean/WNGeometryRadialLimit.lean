import WNGeometryEscapingRay
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Properness of the ordinary word metric turns diverging sequences
in an actual subgroup into geodesic rays. Bounded products against a
coset force the limiting geodesic to leave every fixed-width neighbourhood
of that coset. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex Filter
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- All coordinates of the ray occur on arbitrarily long segments of the
given family. Selection is by the same ultrafilter for every coordinate. -/
theorem radial_limit (m:Marking ev) (a:Nat→Arc (wordDistance m))
    (start:∀n,(a n).first=1) (long:∀n,n≤(a n).n) :
    ∃r:Nat→G,r 0=1 ∧ (∀i j,i ≤ j → (wordDistance m).d (r i) (r j)=j-i) ∧
      ∀i N,∃n,N ≤ n ∧ i≤(a n).n ∧ (a n).v i=r i := by
  classical
  let F := Ultrafilter.of (atTop:Filter Nat)
  have beyond (N:Nat) : ∀ᶠ n in F,N ≤ n := (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  have chooseCoord (i:Nat) : ∃g:G,∀ᶠ n in F,(a n).v i=g := by
    let B := (MullerSchupp.Treewidth.finiteBall m 1 i).toFinset
    have members : ∀ᶠ n in F,∃g∈(B:Set G),(a n).v i=g := by
      filter_upwards [beyond i] with n ineq
      have len := ineq.trans (long n)
      refine ⟨_,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ i ?_),rfl⟩
      have distance := (a n).from_first i len
      rw [start n] at distance
      exact distance.le
    obtain ⟨g,_,hg⟩ := (Ultrafilter.eventually_exists_mem_iff B.finite_toSet).mp members
    exact ⟨g,hg⟩
  choose r steady using chooseCoord
  refine ⟨r,?_,?_,?_⟩
  · obtain ⟨n,hn⟩ := (steady 0).exists
    exact hn.symm.trans (start n)
  · intro i j le
    obtain ⟨n,hi,hj,jn⟩ := ((steady i).and ((steady j).and (beyond j))).exists
    rw [←hi,←hj]
    exact (a n).iso i j le (jn.trans (long n))
  · intro i N
    obtain ⟨n,hv,hn⟩ := ((steady i).and (beyond (max N i))).exists
    exact ⟨n,(Nat.le_max_left ..).trans hn,((Nat.le_max_right ..).trans hn).trans (long n),hv⟩

/-- For every unbounded sequence in a quasiconvex subgroup, bounded
Gromov products with every translate of H give a geodesic ray near the
subgroup escaping all the cosets of H. -/
theorem ray_of_bounded_products (m:Marking ev) (V H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m V Q)
    (x:Nat→G) (inside:∀n,x n∈V) (long:∀n,n≤(wordDistance m).d 1 (x n))
    (outside:∀z:G,∃K N:Nat,∀n,N ≤ n → ∀h∈H,
      (wordDistance m).d 1 (x n)+(wordDistance m).d 1 (z*h) ≤ K+(wordDistance m).d (x n) (z*h)) :
    ∃r k:Nat→G,r 0=1 ∧ (∀i,k i∈V) ∧
      (∀i j,i ≤ j → (wordDistance m).d (r i) (r j)=j-i) ∧
      (∀i,(wordDistance m).d (r i) (k i)≤Q) ∧
      ∀z:G,∀w:Nat,∃N,∀i,N ≤ i → ¬Neighborhood m (·∈H) w (z⁻¹*r i) := by
  classical
  let O := wordDistance m
  choose a starts ends lengths using (fun n=>OrdinaryHyperbolicity.geodesic m (1:G) (x n))
  obtain ⟨r,first,iso,toward⟩ := radial_limit m a starts (fun n=>lengths n ▸ long n)
  have inTube (i:Nat) : ∃h∈V,O.d (r i) h≤Q := by
    obtain ⟨n,_,len,hv⟩ := toward i 0
    rw [←hv]
    exact qc (a n) ((starts n) ▸ V.one_mem) ((ends n) ▸ inside n) i len
  choose k kV close using inTube
  refine ⟨r,k,first,kV,iso,close,?_⟩
  intro z w
  obtain ⟨K,N,prod⟩ := outside z
  refine ⟨K+w+1,?_⟩
  intro i large
  rintro ⟨h,hh,near⟩
  obtain ⟨n,after,limit,matchr⟩ := toward i N
  have lhs : O.d 1 (r i)=i := by simpa [first] using iso 0 i (Nat.zero_le _)
  have closer : O.d (z*h) (r i)≤w := by
    have eq := MullerSchupp.CenterGeometry.dist_translate m.norm z h (z⁻¹*r i)
    change O.d (z*h) (z*(z⁻¹*r i))=O.d h (z⁻¹*r i) at eq
    simpa only [mul_inv_cancel_left] using eq.le.trans near
  have rest := (a n).to_last i limit
  rw [ends n,matchr,lengths n] at rest
  have t := O.triangle (x n) (r i) (z*h)
  rw [O.symm (x n) (r i),O.symm (r i) (z*h)] at t
  have u := O.triangle 1 (z*h) (r i)
  have bad := prod n after h hh
  change O.d 1 (x n)+O.d 1 (z*h)≤K+O.d (x n) (z*h) at bad
  change O.d (r i) (x n)=O.d 1 (x n)-i at rest
  rw [lengths n] at limit
  change i≤O.d 1 (x n) at limit
  omega

#print axioms ray_of_bounded_products
end WellNestedWordProblem.Geometry.Walls
