import WellNestedWordProblem.CubicalGeometry.FiniteMembershipTests
import WNPlaneHyperbolicTorsion

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G}

/-- A finite set of singleton patterns protects every ambient torsion
element and distinguishes all pairs of points in a chosen finite set. -/
theorem finite_torsion_tests (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:I→Subgroup G) (s:Finset G):
    ∃tests:Finset (Pattern G I),∀{A:Type} [Group A] (π:G→*A), (∀w∈tests,ExactPattern H w π) →
      Set.InjOn π (s:Set G) ∧ ∀x∈π.ker,IsOfFinOrder x → x=1:=by
  classical
  let ball:=(MullerSchupp.Treewidth.finiteBall m 1 (2*C+1)).toFinset
  let dif:=(s×ˢs).image (fun p=>p.1⁻¹*p.2)
  let word (g:G):Pattern G I:=[Sum.inl g]
  refine ⟨(ball ∪ dif).image word,?_⟩
  intro A _ π exact_
  have safe (g:G) (mem:g∈ball∪dif):π g=1 → g=1:=
    detects_constant H π g (exact_ _ (Finset.mem_image_of_mem word mem))
  constructor
  · intro a ha b hb eq
    apply inv_mul_eq_one.mp
    apply safe (a⁻¹*b) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))
    simp [eq]
  · intro x hx tor
    let _:=tor.finite_zpowers
    obtain ⟨a,small⟩:=WNPlane.HyperbolicTorsion.finite_orbit_center (wordDistance m) (OrdinaryHyperbolicity.geodesic m)
      C hyp (MullerSchupp.CenterGeometry.dist_translate m.norm) (Subgroup.zpowers x)
    let y:=a⁻¹*x*a
    have dist:=small x (Subgroup.mem_zpowers x)
    have len:m.norm.len y≤2*C+1:=by
      change m.norm.len (a⁻¹*(x*a))≤_ at dist
      simpa [y,mul_assoc] using dist
    have dist' : MullerSchupp.CenterGeometry.dist m.norm 1 ((1:G)*y)=m.norm.len y:=MullerSchupp.CenterGeometry.dist_offset m.norm 1 y
    have near:MullerSchupp.CenterGeometry.dist m.norm 1 y≤2*C+1:=by simpa only [one_mul] using dist'.le.trans len
    have mem:y∈ball:=List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 y _ near)
    have killed:π x=1:=hx
    have one:=safe y (Finset.mem_union_left _ mem) (by simp [y,killed])
    have eq:=congrArg (fun z:G=>a*z*a⁻¹) one
    simpa [y,mul_assoc] using eq

#print axioms finite_torsion_tests
end WellNestedWordProblem.CubicalGeometry.Depth
