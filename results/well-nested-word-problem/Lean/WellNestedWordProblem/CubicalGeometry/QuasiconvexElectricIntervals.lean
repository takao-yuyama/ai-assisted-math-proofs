import WellNestedWordProblem.CubicalGeometry.ElectricMetric

/-! Ordinary quasiconvex sets are quasiconvex in the weaker electric
distance. The statement is given for every point of a metric interval. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

theorem quasiconvex_electric_intervals (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) :
    ∃K : Nat,∀(U : Set G),SetConvex (wordDistance m) U S → ∀x∈U,∀y∈U,∀z,
      (electricDistance m P).d x z+(electricDistance m P).d z y=(electricDistance m P).d x y →
      ∃u∈U,(electricDistance m P).d z u≤K := by
  let O := wordDistance m
  let D := electricDistance m P
  have og := OrdinaryHyperbolicity.geodesic m
  have dg := electric_geodesic m P
  obtain ⟨δ,eh⟩ := coned_hyperbolic m C Q hyp P qc
  obtain ⟨R,tracks⟩ := ElectricTracking.tracks og dg C (Q+1) hyp (contracting m P) (electric_unit_bound m Q P qc)
  refine ⟨δ+2*R+S,?_⟩
  intro U convex x hx y hy z between
  obtain ⟨a,src,dst,len⟩ := dg x y
  obtain ⟨b,b0,b1,_⟩ := og x y
  let i := D.d x z
  have valid : i≤a.n := (Nat.le_add_right (D.d x z) (D.d z y)).trans (between.trans len.symm).le
  have hit : D.d z (a.v i)≤δ := by
    have four := eh z (a.v i) a.first a.last
    rw [a.endpoints,a.to_last i valid,a.from_first i valid,src,dst,D.symm z x] at four
    change D.d x z+D.d z y=D.d x y at between
    change D.d z (a.v i)+a.n≤max (D.d x z+(a.n-i)) (D.d z y+i)+δ at four
    have idx : i=D.d x z := rfl
    change a.n=D.d x y at len
    omega
  have start := b0.trans src.symm
  have stop := b1.trans dst.symm
  obtain ⟨k,hk,near⟩ := WellNestedWordProblem.CubicalGeometry.Coning.reverse_tracks (contracting m P) R b a start stop (tracks b a start stop) i valid
  obtain ⟨u,hu,close⟩ := convex b (b0 ▸ hx) (b1 ▸ hy) k hk
  exact ⟨u,hu,(D.triangle _ _ _).trans (Nat.add_le_add ((D.triangle _ _ _).trans (Nat.add_le_add hit near)) ((contracting m P _ _).trans close))⟩

#print axioms quasiconvex_electric_intervals
end WellNestedWordProblem.CubicalGeometry.Depth
