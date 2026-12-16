import WellNestedWordProblem.CubicalGeometry.FillingPhaseThin
import WellNestedWordProblem.CubicalGeometry.FillingPhaseConvex

/-! A simultaneous centre of any finite coset family with infinite
common stabilizer, using the original projected alphabet for the
radius and the relative alphabet to find a long geodesic. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup

private theorem phase_middle {X:Type} {D O : Distance X} (geo : Geodesic D) (R : Nat) (thin : PhaseThin D O R)
    (contract : ∀x y,D.d x y≤O.d x y) (a b : Arc D) (S i : Nat)
    (left : D.d a.first b.first≤S) (right : D.d a.last b.last≤S)
    (hi : i≤a.n) (start : S+2*R < i) (finish : S+2*R < a.n-i) :
    ∃j≤b.n,O.d (a.v i) (b.v j)≤2*R := by
  obtain ⟨l,l0,l1,ln⟩ := geo a.first b.first
  obtain ⟨r,r0,r1,rn⟩ := geo a.last b.last
  obtain ⟨d,d0,d1,_⟩ := geo a.last b.first
  rcases thin a l d l0.symm d0.symm (l1.trans d1.symm) i hi with ⟨j,hj,h⟩|⟨j,hj,h⟩
  · have close := (contract _ _).trans h
    have tr := D.triangle a.first (l.v j) (a.v i)
    rw [←l0,l.from_first j hj,D.symm (l.v j) (a.v i),l0,a.from_first i hi] at tr
    omega
  · rcases thin d r b (d0.trans r0.symm) d1 r1 j hj with ⟨k,hk,g⟩|⟨k,hk,g⟩
    · have close := (contract _ _).trans h
      have other := (contract _ _).trans g
      have p := D.triangle (a.v i) (d.v j) (r.v k)
      have q := D.triangle (a.v i) (r.v k) a.last
      rw [a.to_last i hi,←r0,D.symm (r.v k) r.first,r.from_first k hk] at q
      omega
    · exact ⟨k,hk,by have := O.triangle (a.v i) (d.v j) (b.v k); omega⟩

variable {A T U J : Type} [GroupLaw A] {ev:T→A} {ev':U→A}

theorem phase_coset_center [Fintype J] (v : Marking ev) (o : Marking ev') (R S : Nat)
    (thin : PhaseThin (wordDistance v) (wordDistance o) R)
    (contract : ∀x y,(wordDistance v).d x y≤(wordDistance o).d x y)
    (H : J→Subgroup A) (r : J→A) (qc : ∀j,PhaseConvex (wordDistance v) (wordDistance o) (H j) S)
    (large : {g:A | ∀j,(r j)⁻¹*g*r j∈H j}.Infinite) :
    ∃x:A,∀j,∃h∈H j,(wordDistance o).d x (r j*h)≤S+2*R := by
  classical
  let D := wordDistance v
  let O := wordDistance o
  let M := Finset.univ.sup (fun i => D.d 1 (r i))
  let t := M+2*R+1
  have ex : ∃g:A,(∀i,(r i)⁻¹*g*r i∈H i) ∧ 2*t<D.d 1 g := by
    by_contra! bad
    exact large ((MullerSchupp.Treewidth.finiteBall v 1 (2*t)).finite_toSet.subset
      (fun g hg=>MullerSchupp.Treewidth.contains_ball v 1 g (2*t) (bad g hg)))
  obtain ⟨g,mem,far⟩ := ex
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic v 1 g
  refine ⟨a.v t,fun j=>?_⟩
  obtain ⟨b,b0,b1,_⟩ := OrdinaryHyperbolicity.geodesic v (r j) (g*r j)
  have cap : D.d 1 (r j)≤M := Finset.le_sup (f:=fun k=>D.d 1 (r k)) (Finset.mem_univ j)
  have eq : D.d g (g*r j)=D.d 1 (r j) := by
    have e := MullerSchupp.CenterGeometry.dist_translate v.norm g 1 (r j)
    change D.d (g*1) (g*r j)=D.d 1 (r j) at e
    simpa using e
  have len : a.n=D.d 1 g := an
  obtain ⟨k,hk,near⟩ := phase_middle (OrdinaryHyperbolicity.geodesic v) R thin contract a b M t
    (by rw [a0,b0]; exact cap) (by rw [a1,b1]; exact eq.le.trans cap)
    (by omega) (by dsimp [t]; omega) (by dsimp [t] at *; omega)
  let c := translateArc v (r j)⁻¹ b
  have c0 : c.first=1 := by change (r j)⁻¹*b.first=1; rw [b0,inv_mul_cancel]
  have c1 : c.last=(r j)⁻¹*g*r j := by change (r j)⁻¹*b.last=_; rw [b1,mul_assoc]
  obtain ⟨h,hh,close⟩ := qc j c (c0 ▸ (H j).one_mem) (c1 ▸ mem j) k hk
  refine ⟨h,hh,?_⟩
  have bound := (MullerSchupp.CenterGeometry.dist_translate o.norm (r j) (c.v k) h).le.trans close
  change O.d (r j*((r j)⁻¹*b.v k)) (r j*h)≤S at bound
  rw [mul_inv_cancel_left] at bound
  have tri := O.triangle (a.v t) (b.v k) (r j*h)
  change O.d (a.v t) (b.v k)≤2*R at near
  change O.d (a.v t) (r j*h)≤S+2*R
  omega

#print axioms phase_coset_center
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
