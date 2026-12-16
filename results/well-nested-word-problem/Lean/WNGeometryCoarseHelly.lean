import WNGeometryOrientationCore
import WNGeometryHalfspaces

/-! Uniform coarse Helly for quasiconvex subsets of the ordinary Cayley
graph. The bound is independent of the size of the family; the family
may be infinite when its members have bounded distance from one basepoint. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def NearSet (O:Distance G) (R:Nat) (x:G) (U:Set G) := ∃v∈U,O.d x v≤R

private theorem at_radius_near (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (b c s:Arc (wordDistance m)) (start:b.first=s.first) (end1:s.last=c.first) (end2:b.last=c.last)
    (i:Nat) (ib:b.n ≤ i) (valid:i≤s.n) (U:Set G) (Q:Nat) (qc:SetConvex (wordDistance m) U Q)
    (xU:c.first∈U) (yU:c.last∈U) : NearSet (wordDistance m) (4*C+Q) (s.v i) U := by
  let O := wordDistance m
  rcases triangle_near C hyp s b c start.symm end1 end2 i valid with ⟨j,jb,near⟩|⟨k,kc,near⟩
  · have a := O.triangle s.first (b.v j) (s.v i)
    rw [s.from_first i valid,O.symm (b.v j) (s.v i),←start,b.from_first j jb] at a
    have t := O.triangle (s.v i) (b.v j) b.last
    rw [b.to_last j jb] at t
    refine ⟨b.last,end2 ▸ yU,?_⟩
    change O.d (s.v i) (b.v j)≤2*C at near
    change O.d (s.v i) b.last≤4*C+Q
    omega
  · obtain ⟨u,hu,du⟩ := qc c xU yU k kc
    refine ⟨u,hu,?_⟩
    have t := O.triangle (s.v i) (c.v k) u
    change O.d (s.v i) (c.v k)≤2*C at near; change O.d (c.v k) u≤Q at du
    change O.d (s.v i) u≤4*C+Q; omega

private theorem nearest_follows (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (s b c:Arc (wordDistance m)) (root:s.first=b.first) (end1:s.last=c.first) (end2:b.last=c.last)
    (U:Set G) (Q:Nat) (qc:SetConvex (wordDistance m) U Q) (xU:c.first∈U) (zU:c.last∈U)
    (minimal:∀u∈U,b.n≤(wordDistance m).d s.first u) (bn:b.n≤s.n) (large:Q+2*C+1≤b.n) :
    (wordDistance m).d b.last (s.v b.n) ≤ 2*(Q+2*C+1)+4*C := by
  let O := wordDistance m
  let R := Q+2*C+1
  let t := b.n-R
  have tb : t≤b.n := Nat.sub_le ..
  have st := tb.trans bn
  have tval : t+(Q+2*C+1)=b.n := by dsimp [t,R]; omega
  rcases triangle_near C hyp s b c root end1 end2 t st with ⟨j,jb,near⟩|⟨k,kc,near⟩
  · have tr := O.triangle s.first (b.v j) (s.v t)
    rw [s.from_first t st,root,b.from_first j jb] at tr
    rw [O.symm (b.v j) (s.v t)] at tr
    have walk := O.triangle b.last (b.v j) (s.v t)
    rw [O.symm b.last (b.v j),b.to_last j jb,O.symm (b.v j) (s.v t)] at walk
    have travel := O.triangle b.last (s.v t) (s.v b.n)
    rw [s.iso t b.n tb bn] at travel
    change O.d (s.v t) (b.v j)≤2*C at near
    change O.d b.last (s.v b.n)≤2*(Q+2*C+1)+4*C
    omega
  · obtain ⟨u,hu,d⟩ := qc c xU zU k kc
    have a := O.triangle s.first (s.v t) (c.v k)
    rw [s.from_first t st] at a
    have e := O.triangle s.first (c.v k) u
    have lo := minimal u hu
    change O.d (s.v t) (c.v k)≤2*C at near; change O.d (c.v k) u≤Q at d
    change b.n≤O.d s.first u at lo
    omega

/-- Quasiconvex sets with pairwise nonempty intersections have a common
uniform neighbourhood, once they have some possibly nonuniform common
neighbourhood. No cardinality or local finiteness is needed for the sets. -/
theorem coarse_helly (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (F:Set (Set G)) (Q:Nat) (qc:∀U∈F,SetConvex (wordDistance m) U Q)
    (meets:∀U∈F,∀V∈F,∃x∈U,x∈V)
    (bounded:∃r:Nat,∀U∈F,NearSet (wordDistance m) r 1 U) :
    ∃z:G,∀U∈F,NearSet (wordDistance m) (2*(Q+2*C+1)+8*C+Q) z U := by
  classical
  let O := wordDistance m
  let n := Nat.find bounded
  have all : ∀U∈F,NearSet O n 1 U := Nat.find_spec bounded
  by_cases small:n≤Q+2*C+1
  · refine ⟨1,?_⟩
    intro U h; obtain ⟨u,hu,d⟩ := all U h; exact ⟨u,hu,d.trans (by omega)⟩
  have critical : ∃A∈F,∀u∈A,n≤O.d 1 u := by
    by_contra! avoid
    have earlier : ∀U∈F,NearSet O (n-1) 1 U := by
      intro U hu; obtain ⟨z,hz,d⟩ := avoid U hu; exact ⟨z,hz,by omega⟩
    exact (Nat.not_lt_of_ge (Nat.find_min' bounded earlier)) (by change n-1<n; omega)
  obtain ⟨A,member,lower⟩ := critical
  obtain ⟨z,zA,cap⟩ := all A member
  have exactR := Nat.le_antisymm cap (lower z zA)
  refine ⟨z,?_⟩
  intro B bF
  obtain ⟨p,pA,pB⟩ := meets A member B bF
  obtain ⟨s,s0,sp,ns⟩ := OrdinaryHyperbolicity.geodesic m 1 p
  obtain ⟨b,b0,bz,nb⟩ := OrdinaryHyperbolicity.geodesic m 1 z
  obtain ⟨c,cp,cz,nc⟩ := OrdinaryHyperbolicity.geodesic m p z
  have nb' : b.n=n := nb.trans exactR
  have nS : n≤s.n := ns ▸ lower p pA
  have near := nearest_follows m C hyp s b c (s0.trans b0.symm) (sp.trans cp.symm) (bz.trans cz.symm)
    A Q (qc A member) (cp ▸ pA) (cz ▸ zA) (fun u hu=>nb' ▸ s0 ▸ lower u hu) (nb' ▸ nS) (nb' ▸ by omega)
  rw [bz,nb'] at near
  obtain ⟨v,vB,vr⟩ := all B bF
  obtain ⟨e,e0,ev',ne⟩ := OrdinaryHyperbolicity.geodesic m 1 v
  obtain ⟨f,fp,fv,_⟩ := OrdinaryHyperbolicity.geodesic m p v
  obtain ⟨u,hu,d⟩ := at_radius_near m C hyp e f s (e0.trans s0.symm) (sp.trans fp.symm) (ev'.trans fv.symm)
    n (ne ▸ vr) nS B Q (qc B bF) (fp ▸ pB) (fv ▸ vB)
  refine ⟨u,hu,?_⟩
  have tr := O.triangle z (s.v n) u
  change O.d z (s.v n)≤2*(Q+2*C+1)+4*C at near; change O.d (s.v n) u≤4*C+Q at d
  change O.d z u≤2*(Q+2*C+1)+8*C+Q; omega

#print axioms coarse_helly
end WellNestedWordProblem.Geometry.Walls
