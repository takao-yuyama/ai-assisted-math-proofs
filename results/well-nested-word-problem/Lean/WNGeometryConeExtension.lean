import WNGeometryRadialLimit

/-! Quantitative extension of arbitrary vertices of an unbounded
quasiconvex subgroup, with uniformly bounded backwards travel.
The two possible forward directions are built from the two halves
of a long geodesic with its midpoint close to the subgroup. -/
namespace WellNestedWordProblem.Geometry.Walls.Product
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

noncomputable def mag (m:Marking ev) (x:G) : Int := (wordDistance m).d 1 x
noncomputable def gp (m:Marking ev) (x y:G) : Int := mag m x+mag m y-(wordDistance m).d x y

theorem sym (m:Marking ev) (x y:G) : gp m x y=gp m y x := by unfold gp; rw [(wordDistance m).symm x y]; omega

theorem four (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (x y z:G) :
    min (gp m x y) (gp m y z) ≤ gp m x z+C := by
  let O := wordDistance m
  have h := hyp x z y 1
  rw [O.symm y 1,O.symm z 1,O.symm x 1] at h
  change O.d x z+O.d 1 y ≤ max (O.d x y+O.d 1 z) (O.d 1 x+O.d y z)+C at h
  change min ((O.d 1 x:Int)+O.d 1 y-O.d x y) ((O.d 1 y:Int)+O.d 1 z-O.d y z) ≤
    (O.d 1 x:Int)+O.d 1 z-O.d x z+C
  omega

theorem translated (m:Marking ev) (g x y:G) :
    (wordDistance m).d (g*x) (g*y)=(wordDistance m).d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y

theorem gap_mul (m:Marking ev) (x y:G) :
    gp m x (x*y)=2*mag m x-gp m x⁻¹ y := by
  let O := wordDistance m
  have a : O.d x (x*y)=O.d 1 y := by simpa using translated m x 1 y
  have b : O.d x⁻¹ y=O.d 1 (x*y) := by simpa using (translated m x x⁻¹ y).symm
  have c : O.d 1 x⁻¹=O.d 1 x := by rw [←O.symm x 1]; simpa using (translated m x 1 x⁻¹).symm
  change (O.d 1 x:Int)+O.d 1 (x*y)-O.d x (x*y) =
    2*(O.d 1 x:Int)-((O.d 1 x⁻¹:Int)+O.d 1 y-O.d x⁻¹ y)
  rw [a,b,c]; omega

theorem pair (m:Marking ev) (V:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m V Q)
    (unbounded:∀n:Nat,∃v∈V,n≤(wordDistance m).d 1 v) (M:Nat) :
    ∃u∈V,∃v∈V,M≤(wordDistance m).d 1 u ∧ M≤(wordDistance m).d 1 v ∧ gp m u v≤2*Q := by
  let O := wordDistance m
  let mid := M+Q
  obtain ⟨y,hy,big⟩ := unbounded (2*mid)
  obtain ⟨a,a0,ay,extent⟩ := OrdinaryHyperbolicity.geodesic m 1 y
  change 2*mid≤O.d 1 y at big
  change a.n=O.d 1 y at extent
  have valid : mid≤a.n := by omega
  obtain ⟨p,hp,near⟩ := qc a (a0 ▸ V.one_mem) (ay ▸ hy) mid valid
  let c := a.v mid
  have pre : O.d 1 c=mid := by simpa [a0,c] using a.from_first mid valid
  have post : O.d c y=a.n-mid := by simpa [ay,c] using a.to_last mid valid
  change O.d c p≤Q at near
  have d₁ : O.d 1 p⁻¹=O.d 1 p := by rw [←O.symm p 1]; simpa using (translated m p 1 p⁻¹).symm
  have d₂ : O.d 1 (p⁻¹*y)=O.d p y := by simpa using translated m p⁻¹ p y
  have d₃ : O.d p⁻¹ (p⁻¹*y)=O.d 1 y := by simpa using translated m p⁻¹ 1 y
  refine ⟨p⁻¹,V.inv_mem hp,p⁻¹*y,V.mul_mem (V.inv_mem hp) hy,?_,?_,?_⟩
  · change M≤O.d 1 p⁻¹
    rw [d₁]
    have tr := O.triangle 1 p c; rw [O.symm p c] at tr; dsimp [mid] at pre; omega
  · change M≤O.d 1 (p⁻¹*y)
    rw [d₂]
    have tr := O.triangle c p y; dsimp [mid] at big post; omega
  · change (O.d 1 p⁻¹:Int)+O.d 1 (p⁻¹*y)-O.d p⁻¹ (p⁻¹*y)≤2*Q
    rw [d₁,d₂,d₃]
    have l := O.triangle 1 c p
    have r := O.triangle p c y
    rw [O.symm p c] at r
    omega

theorem extend (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (V:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m V Q)
    (unbounded:∀n:Nat,∃v∈V,n≤(wordDistance m).d 1 v) (x:G) (hx:x∈V) (M:Nat) :
    ∃y∈V,M≤(wordDistance m).d 1 y ∧ 2*mag m x-(2*Q+C)≤gp m x y := by
  let O := wordDistance m
  obtain ⟨u,hu,v,hv,ul,vl,small⟩ := pair m V Q qc unbounded (M+2*Q+C)
  have select := four m C hyp u x⁻¹ v
  rw [sym m u x⁻¹] at select
  have choice : ∃t∈V,M+2*Q+C≤O.d 1 t ∧ gp m x⁻¹ t≤2*Q+C := by
    by_cases hit:gp m x⁻¹ u≤2*Q+C
    · exact ⟨u,hu,ul,hit⟩
    · exact ⟨v,hv,vl,by omega⟩
  obtain ⟨t,ht,long,good⟩ := choice
  have eq := gap_mul m x t
  have d : O.d x (x*t)=O.d 1 t := by simpa using translated m x 1 t
  refine ⟨x*t,V.mul_mem hx ht,?_,by omega⟩
  change M≤O.d 1 (x*t)
  change (O.d 1 x:Int)+O.d 1 (x*t)-O.d x (x*t) = 2*(O.d 1 x:Int)-gp m x⁻¹ t at eq
  rw [d] at eq
  omega

#print axioms extend
end WellNestedWordProblem.Geometry.Walls.Product
