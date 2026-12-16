import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexCore
import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseHyperbolicity
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexSpecialCore

/-! The hyperbolicity and interval bounds for a superconvex core
are both consequences of the original word metric and the given
proper cocompact cubical action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

theorem unit_lipschitz {V W:Type} {D:Distance V} {O:Distance W} (geo:Geodesic D) (f:V→W) (L:Nat)
    (unit:∀x y,D.d x y=1→O.d (f x) (f y)≤L):∀x y,O.d (f x) (f y)≤L*D.d x y:=by
  intro x y
  obtain ⟨a,a0,a1,n⟩:=geo x y
  have walk (i:Nat) (hi:i≤a.n):O.d (f a.first) (f (a.v i))≤L*i:=by
    induction i with
    | zero=>simp [Arc.first,O.refl]
    | succ i ih=>
      have step:=unit (a.v i) (a.v (i+1)) (by rw [a.iso _ _ (by omega) hi]; omega)
      exact (O.triangle _ (f (a.v i)) _).trans ((Nat.add_le_add (ih (by omega)) step).trans_eq (Nat.mul_succ ..).symm)
  simpa only [←a0,←a1,←a.endpoints] using (show O.d (f a.first) (f a.last)≤L*a.n from walk a.n (le_refl _))

theorem region_control (m:Marking ev) (o:V seeds) (A L B:Nat)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (dense:∀v,(dualGraph seeds).Reachable o v→∃g:G,(dualGraph seeds).dist v (translateChoice g o)≤A)
    (lip:∀g h:G,(dualGraph seeds).dist (translateChoice g o) (translateChoice h o)≤L*(wordDistance m).d g h)
    (proper:∀g h:G,(dualGraph seeds).dist (translateChoice g o) (translateChoice h o)≤2*A+1→(wordDistance m).d g h≤B):
    ∃f:Region o→G,Nonempty (MetricControl (regionDistance o) (wordDistance m) f):=by
  classical
  let X:=dualGraph seeds
  let O:=wordDistance m
  let D:=regionDistance o
  let act (g:G):=translateChoice g o
  let f (v:Region o):=(dense v.val v.property).choose
  have near (v:Region o):X.dist v.val (act (f v))≤A:=(dense v.val v.property).choose_spec
  have orbitDist (v w:Region o):X.dist (act (f v)) (act (f w))≤2*A+D.d v w:=by
    have h: X.Reachable (act (f v)) v.val:=(conn _).symm.trans v.property
    have k: X.Reachable w.val (act (f w)):=w.property.symm.trans (conn _)
    have tri:=h.dist_triangle_left (act (f w))
    have trj:=k.dist_triangle_right v.val
    have nv:=near v; have nw:=near w
    rw [X.dist_comm (u:=v.val) (v:=act (f v))] at nv
    change _≤2*A+X.dist v.val w.val
    omega
  refine ⟨f,⟨⟨B,2*A+L+1,unit_lipschitz (region_geodesic o) f B ?_,?_⟩⟩⟩
  · intro v w edge
    apply proper
    exact (orbitDist v w).trans (by rw [show D.d v w=1 from edge])
  · intro v w
    have h:X.Reachable v.val (act (f v)):=v.property.symm.trans (conn _)
    have k:X.Reachable (act (f w)) w.val:=(conn _).symm.trans w.property
    have tri:=h.dist_triangle_left w.val
    have trj:=k.dist_triangle_right (act (f v))
    have nv:=near v; have nw:=near w
    rw [X.dist_comm (u:=w.val) (v:=act (f w))] at nw
    have bound:X.dist (act (f v)) (act (f w))≤L*O.d (f v) (f w):=lip _ _
    have prod:=Nat.mul_le_mul_right (O.d (f v) (f w)) (show L≤2*A+L+1 by omega)
    change X.dist v.val w.val≤(2*A+L+1)*(O.d (f v) (f w)+1)
    rw [Nat.mul_succ]
    omega

theorem orbital_superconvex (m:Marking ev) (H:Subgroup G) (o:V seeds) (C Q:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (qc:IsQuasiconvex m H Q)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (F:Finset (V seeds)) (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite):
    ∃R:Nat,Superconvex.ContainsLines (regionDistance o) (hullRegion H o R) ∧
      ∃F:Finset (V seeds),∀v∈hullRegion H o R,∃h:H,∃u∈F,translateChoice h.val u=v.val:=by
  obtain ⟨A,dense⟩:=orbit_dense o conn F cocompact
  obtain ⟨L,lip⟩:=orbit_lipschitz m o conn
  obtain ⟨B,bound⟩:=orbit_proper m o conn proper fixed (2*A+1)
  obtain ⟨f,⟨ctrl⟩⟩:=region_control m o A L B conn dense lip bound
  obtain ⟨J,jhyp⟩:=Tracking.hyperbolic_pullback (region_geodesic o) (OrdinaryHyperbolicity.geodesic m) ctrl C hyp
  obtain ⟨D,interval⟩:=orbit_interval_close m H o C Q A L B hyp qc conn dense lip bound
  exact ⟨_,superconvex_core H o J D jhyp interval (fun h=>conn h.val) proper⟩

#print axioms orbital_superconvex
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

