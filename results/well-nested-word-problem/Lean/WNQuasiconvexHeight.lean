import WNGeometryPolygonTracking

namespace WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.Geometry.TriangleCore
variable {V:Type} {D:Distance V}

/-- An interior point of the long side of a quadrilateral sees its opposite
side with error independent of the lengths of the two connecting sides. -/
theorem quadrilateral_middle (geo:Geodesic D) (C:Nat) (hyp:Rips.FourPoint D C)
    (a b:Arc D) (S i:Nat) (left:D.d a.first b.first ≤ S) (right:D.d a.last b.last ≤ S)
    (hi:i≤a.n) (start:S+4*C < i) (finish:S+4*C < a.n-i) :
    ∃j≤b.n,D.d (a.v i) (b.v j)≤4*C := by
  obtain ⟨l,l0,l1,ln⟩ := geo a.first b.first
  obtain ⟨r,r0,r1,rn⟩ := geo a.last b.last
  obtain ⟨d,d0,d1,_⟩ := geo a.last b.first
  rcases triangle_near C hyp a l d l0.symm d0.symm (l1.trans d1.symm) i hi with ⟨j,hj,h⟩|⟨j,hj,h⟩
  · have dist := D.triangle a.first (l.v j) (a.v i)
    rw [←l0,l.from_first j hj,D.symm (l.v j) (a.v i),l0,a.from_first i hi] at dist
    omega
  · rcases triangle_near C hyp d r b (d0.trans r0.symm) d1 r1 j hj with ⟨k,hk,hk'⟩|⟨k,hk,hk'⟩
    · have u := D.triangle (a.v i) (d.v j) (r.v k)
      have v := D.triangle (a.v i) (r.v k) a.last
      rw [a.to_last i hi,←r0,D.symm (r.v k) r.first,r.from_first k hk] at v
      omega
    · exact ⟨k,hk,by have := D.triangle (a.v i) (d.v j) (b.v k); omega⟩

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G}

/-- A finite family of cosets with infinite common stabilizer meets one
ball. The radius only involves the uniform quasiconvexity and hyperbolicity
constants. The subgroups in the family may differ. -/
theorem coset_center [Fintype I] (m:Marking ev) (C Q:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:I→Subgroup G) (r:I→G) (qc:∀i,IsQuasiconvex m (H i) Q)
    (large:{g:G | ∀i,(r i)⁻¹*g*r i∈H i}.Infinite) :
    ∃x:G,∀i,∃h∈H i,(wordDistance m).d x (r i*h)≤Q+4*C := by
  classical
  let O := wordDistance m
  let S := Finset.univ.sup (fun i=>O.d 1 (r i))
  let t := S+4*C+1
  have ex : ∃g:G,(∀i,(r i)⁻¹*g*r i∈H i) ∧ 2*t<O.d 1 g := by
    by_contra! bad
    exact large ((MullerSchupp.Treewidth.finiteBall m 1 (2*t)).finite_toSet.subset
      (fun g hg=>MullerSchupp.Treewidth.contains_ball m 1 g (2*t) (bad g hg)))
  obtain ⟨g,member,far⟩ := ex
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic m 1 g
  refine ⟨a.v t,fun i=>?_⟩
  obtain ⟨b,b0,b1,_⟩ := OrdinaryHyperbolicity.geodesic m (r i) (g*r i)
  have cap : O.d 1 (r i) ≤ S := Finset.le_sup (f:=fun j=>O.d 1 (r j)) (Finset.mem_univ i)
  have eq : O.d g (g*r i)=O.d 1 (r i) := by
    have e := MullerSchupp.CenterGeometry.dist_translate m.norm g 1 (r i)
    change O.d (g*1) (g*r i)=O.d 1 (r i) at e
    simpa using e
  have len : a.n=O.d 1 g := an
  obtain ⟨j,hj,near⟩ := quadrilateral_middle (OrdinaryHyperbolicity.geodesic m) C hyp a b S t
    (by rw [a0,b0]; exact cap) (by rw [a1,b1]; exact eq.le.trans cap)
    (by omega) (by dsimp [t]; omega) (by dsimp [t] at *; omega)
  let coset : Set G := ((r i)*·) '' (H i:Set G)
  have ini : b.first∈coset := ⟨1,(H i).one_mem,by change r i*1=b.first; rw [b0,mul_one]⟩
  have last : b.last∈coset := ⟨_,member i,by rw [b1]; group⟩
  obtain ⟨y,⟨h,hh,he⟩,close⟩ := translate m (H i:Set G) Q (qc i) (r i) b ini last j hj
  refine ⟨h,hh,?_⟩
  change r i*h=y at he
  rw [he]
  have triangle := O.triangle (a.v t) (b.v j) y
  change O.d (a.v t) (b.v j)≤4*C at near
  change O.d (b.v j) y≤Q at close
  change O.d (a.v t) y≤Q+4*C
  omega

end WellNestedWordProblem.Geometry.Quasiconvex
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.coset_center
