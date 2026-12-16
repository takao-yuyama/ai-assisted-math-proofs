import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalMarkedArc
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasigeodesicTracking
import WNGeometryOrdinaryHyperbolicity
import WNGeometryBoundedCancellation

/-! Word-metric quasiconvexity gives interval quasiconvexity for the
orbit of a subgroup under a proper cocompact cubical action. This
step uses only explicit orbit estimates, and preserves a specified
vertex on a cubical geodesic. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

theorem orbit_interval_close (m:Marking ev) (H:Subgroup G) (o:V seeds) (C Q A L B:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (qc:IsQuasiconvex m H Q)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (dense:∀v,(dualGraph seeds).Reachable o v→∃g:G,(dualGraph seeds).dist v (translateChoice g o)≤A)
    (lip:∀g h:G,(dualGraph seeds).dist (translateChoice g o) (translateChoice h o) ≤ L*(wordDistance m).d g h)
    (proper:∀g h:G,(dualGraph seeds).dist (translateChoice g o) (translateChoice h o) ≤ 2*A+1 → (wordDistance m).d g h≤B) :
    ∃D:Nat,IntervalClose (orbit H o) D := by
  classical
  let X:=dualGraph seeds
  let D:=wordDistance m
  let act (g:G):=translateChoice g o
  let P:=2*A+L+1
  obtain ⟨K,tracked⟩:=Tracking.tracks C B P hyp
  refine ⟨A+L*(K+Q),?_⟩
  intro x hx y hy u bt
  have xconn:X.Reachable o x:=by obtain ⟨h,rfl⟩:=hx; exact conn h.val
  obtain ⟨v,n,i,src,dst,valid,mark,walk,iso⟩:=marked_arc bt
  have sel (j:Nat) : ∃g:G,X.dist (v j) (act g)≤A ∧ (v j∈orbit H o → g∈H) := by
    by_cases member:v j∈orbit H o
    · obtain ⟨h,e⟩:=member
      exact ⟨h.val,by rw [←e]; simp [act],fun _=>h.property⟩
    · obtain ⟨g,hg⟩:=dense (v j) (xconn.trans (walk j))
      exact ⟨g,hg,fun h=>(member h).elim⟩
  choose f near inside using sel
  have reach (j:Nat) : X.Reachable (v j) (act (f j)):=(xconn.trans (walk j)).symm.trans (conn _)
  have out (j k:Nat) : X.dist (act (f j)) (act (f k))≤2*A+X.dist (v j) (v k) := by
    have left:=(reach j).symm.dist_triangle_left (v k)
    have right:=(reach k).dist_triangle_right (act (f j))
    have eq:X.dist (act (f j)) (v j)=X.dist (v j) (act (f j)):=SimpleGraph.dist_comm
    have d:=near j; have d':=near k
    omega
  have ded (j k:Nat) : X.dist (v j) (v k)≤2*A+L*D.d (f j) (f k) := by
    have left:=(reach j).dist_triangle_left (act (f k))
    have right:=(reach k).symm.dist_triangle_right (v j)
    have eq:X.dist (act (f k)) (v k)=X.dist (v k) (act (f k)):=SimpleGraph.dist_comm
    have nearj:=near j; have neark:=near k
    have l:X.dist (act (f j)) (act (f k))≤L*D.d (f j) (f k):=lip _ _
    omega
  let a:Tracking.QuasiPath D B P:={
    n:=n
    v:=f
    step:=by
      intro j hj
      apply proper
      have tr:=out j (j+1)
      change (dualGraph seeds).dist _ _≤_ at tr
      rw [iso j (j+1) (by omega) hj] at tr
      simpa only [Nat.add_sub_cancel_left] using tr
    parameter:=by
      intro j k order hk
      have d:=ded j k
      change (dualGraph seeds).dist (v j) (v k)≤_ at d
      rw [iso j k order hk] at d
      exact d.trans (by dsimp [P]; nlinarith only [Nat.zero_le (A*D.d (f j) (f k)),Nat.zero_le (D.d (f j) (f k)),Nat.zero_le L]) }
  obtain ⟨b,bs,be,_⟩:=OrdinaryHyperbolicity.geodesic m (f 0) (f n)
  obtain ⟨j,hj,d⟩:=tracked a b bs be i valid
  obtain ⟨z,hz,dd⟩:=qc b (bs ▸ inside 0 (src ▸ hx)) (be ▸ inside n (dst ▸ hy)) j hj
  have fdist:D.d (f i) z≤K+Q:=(D.triangle _ (b.v j) _).trans (Nat.add_le_add d dd)
  refine ⟨act z,⟨⟨z,hz⟩,rfl⟩,mark ▸ (xconn.trans (walk i)).symm.trans (conn z),?_⟩
  rw [←mark]
  exact ((reach i).dist_triangle_left (act z)).trans (Nat.add_le_add (near i) ((lip (f i) z).trans (Nat.mul_le_mul_left _ fdist)))

#print axioms orbit_interval_close
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

