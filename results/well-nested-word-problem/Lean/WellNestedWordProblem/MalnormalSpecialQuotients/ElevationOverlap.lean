import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSuperconvexMap
import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners
import WellNestedWordProblem.CubicalGeometry.PeripheralNeighborhoods

/-! Distinct translates of the thick superconvex peripheral
carriers have uniformly bounded coarse overlap in the cubical
metric. The bound is independent of both translates. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)} [Fintype I]
variable (P:I→Subgroup G) (o:V seeds)
def elevation (R:I→Nat) (c:Coset P):Set (Region o):=
  {v|∃u∈hullRegion (P c.label) o (R c.label),translateChoice c.coset.out u.val=v.val}

theorem elevation_near (R D:I→Nat) (qc:∀i,IntervalClose (orbit (P i) o) (D i))
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (proper:∀r,(ball o r).Finite):
    ∃B:Nat,∀c:Coset P,∀v∈elevation P o R c,∃g:G,representative P c.label g=c ∧
      (dualGraph seeds).dist v.val (translateChoice g o)≤B:=by
  classical
  choose B hB using fun i=>bounded_thick_hull (P i) o (R i) (D i) (qc i) (fun h=>conn h.val) proper
  refine ⟨Finset.univ.sup B,?_⟩
  rintro ⟨i,s⟩ v ⟨u,hu,e⟩
  obtain ⟨_,⟨h,rfl⟩,near⟩:=hB i u.val u.property hu
  refine ⟨s.out*h.val,?_,?_⟩
  · apply congrArg (Coset.mk i)
    simpa only [QuotientGroup.mk_mul_of_mem _ h.property] using (QuotientGroup.out_eq' s)
  · rw [←e,←translateChoice_mul,translated_distance s.out near.1.symm,SimpleGraph.dist_comm]
    exact near.2.trans (Finset.le_sup (f:=B) (Finset.mem_univ i))

theorem elevation_overlap (m:Marking ev) (R D:I→Nat) (qc:∀i,IntervalClose (orbit (P i) o) (D i))
    (am:∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G)→i=j∧r∈P i)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (F:Finset (V seeds))
    (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite)
    (radius:Nat):∃M:Nat,∀c d:Coset P,c≠d→OverlapBound (regionDistance o) (elevation P o R c) (elevation P o R d) radius M:=by
  classical
  let X:=dualGraph seeds
  let O:=wordDistance m
  let act (g:G):=translateChoice g o
  obtain ⟨A,dense⟩:=orbit_dense o conn F cocompact
  obtain ⟨L,lip⟩:=orbit_lipschitz m o conn
  obtain ⟨B,close⟩:=elevation_near P o R D qc conn proper
  obtain ⟨K,wordNear⟩:=orbit_proper m o conn proper fixed (A+radius+B)
  obtain ⟨N,wordBound⟩:=bounded_neighborhoods m P am K
  let f (v:Region o):G:=(dense v.val v.property).choose
  have selected (v:Region o):X.dist v.val (act (f v))≤A:=(dense v.val v.property).choose_spec
  have nearby (c:Coset P) (v:Region o) (hv:v∈Superconvex.neighborhood (regionDistance o) (elevation P o R c) radius):
      Near m P c (f v) K:=by
    obtain ⟨u,hu,dist⟩:=hv
    obtain ⟨g,tag,short⟩:=close c u hu
    have rv:X.Reachable (act (f v)) v.val:=(conn _).symm.trans v.property
    have ug:X.Reachable u.val (act g):=u.property.symm.trans (conn g)
    have a:=rv.dist_triangle_left (act g)
    have b:=ug.dist_triangle_right v.val
    have s:=selected v
    rw [X.dist_comm (u:=v.val) (v:=act (f v))] at s
    change X.dist v.val u.val≤radius at dist
    change X.dist u.val (act g)≤B at short
    exact ⟨g,tag,wordNear _ _ (by change X.dist (act (f v)) (act g)≤_;omega)⟩
  refine ⟨2*A+L*N,?_⟩
  intro c d ne v hv w hw
  have word:=wordBound c d ne (f v) (f w) (nearby c v hv.1) (nearby d v hv.2) (nearby c w hw.1) (nearby d w hw.2)
  have length:X.dist (act (f v)) (act (f w))≤L*N:=(lip _ _).trans (Nat.mul_le_mul_left L word)
  have a: X.Reachable v.val (act (f v)):=v.property.symm.trans (conn _)
  have b: X.Reachable (act (f w)) w.val:=(conn _).symm.trans w.property
  have t:=a.dist_triangle_left w.val
  have j:=b.dist_triangle_right (act (f v))
  have sv:=selected v;have sw:=selected w
  rw [X.dist_comm (u:=w.val) (v:=act (f w))] at sw
  change X.dist v.val w.val≤_
  omega

#print axioms elevation_overlap
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

