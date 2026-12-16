import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOrbitMetric

/-! Word hyperbolicity and word quasiconvexity pass to the
specified orbit in the full local development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G L V T:Type} [GroupLaw G] [Fintype L] [Finite V] {E:L→L→Prop} {ev:T→G}
variable (X:Local E V) (o:V) (e:G≃*loops X o) (m:Marking ev)

theorem local_control:∃(A K:Nat) (s:sites X o→G),Nonempty (MetricControl (metric X o) (wordDistance m) s) ∧
    (∀g:G,s (orbitPoint X o e g)=g) ∧
    (∀v,(metric X o).d v (orbitPoint X o e (s v))≤A) ∧
    (∀g h:G,(metric X o).d (orbitPoint X o e g) (orbitPoint X o e h)≤K*(wordDistance m).d g h):=by
  let D:=metric X o
  let O:=wordDistance m
  let φ:=orbitPoint X o e
  obtain ⟨A,s,left,close⟩:=selection X o e
  obtain ⟨K,lip⟩:=orbit_lip X o e m
  obtain ⟨B,proper⟩:=orbit_proper X o e m (2*A+1)
  refine ⟨A,K,s,⟨⟨B,2*A+K+1,unit_lipschitz (geodesic X o) s B ?_,?_⟩⟩,left,close,lip⟩
  · intro v w one
    apply proper
    have a:=D.triangle (φ (s v)) v w
    have b:=D.triangle (φ (s v)) w (φ (s w))
    have c:=close v;have f:=close w
    rw [D.symm (φ (s v)) v] at a
    change D.d v (φ (s v))≤A at c
    change D.d w (φ (s w))≤A at f
    change D.d v w=1 at one
    change D.d (φ (s v)) (φ (s w))≤_;omega
  · intro v w
    have a:=D.triangle v (φ (s v)) (φ (s w));have b:=D.triangle v (φ (s w)) w
    have c:=close v;have f:=close w
    rw [D.symm (φ (s w)) w] at b
    have l:=lip (s v) (s w)
    change D.d (φ (s v)) (φ (s w))≤K*O.d (s v) (s w) at l
    change D.d v (φ (s v))≤A at c
    change D.d w (φ (s w))≤A at f
    have large:=Nat.mul_le_mul_right (O.d (s v) (s w)) (show K≤2*A+K+1 by omega)
    change D.d v w≤(2*A+K+1)*(O.d (s v) (s w)+1)
    rw [Nat.mul_succ];omega

theorem marked_orbits (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C):
    ∃J:Nat,Rips.FourPoint (metric X o) J ∧ ∀(H:Subgroup G) (Q:Nat),IsQuasiconvex m H Q→
      ∃R:Nat,SetConvex (metric X o) (orbitSites X o (H.map (inclusion X o e))) R:=by
  let D:=metric X o
  let O:=wordDistance m
  let φ:=orbitPoint X o e
  obtain ⟨A,K,s,⟨ctrl⟩,exact_,close,lip⟩:=local_control X o e m
  obtain ⟨J,hyper⟩:=Tracking.hyperbolic_pullback (geodesic X o) (OrdinaryHyperbolicity.geodesic m) ctrl C hyp
  obtain ⟨M,corr⟩:=coarse_arc_correspondence ctrl C hyp
  refine ⟨J,hyper,?_⟩
  intro H Q qc
  have detects (v:sites X o) (hv:v∈orbitSites X o (H.map (inclusion X o e))):s v∈H:=by
    obtain ⟨g,hg,eq⟩:=hv
    obtain rfl:φ g=v:=Subtype.ext eq
    change s (orbitPoint X o e g)∈H
    rw [exact_];exact hg
  refine ⟨A+K*(M+Q),?_⟩
  intro a hs ht i hi
  obtain ⟨p,p0,p1,_⟩:=OrdinaryHyperbolicity.geodesic m (s a.first) (s a.last)
  obtain ⟨j,hj,at_j⟩:=(corr a p p0.symm p1.symm).1 i hi
  obtain ⟨g,hg,ng⟩:=qc p (p0 ▸ detects a.first hs) (p1 ▸ detects a.last ht) j hj
  have near:O.d (s (a.v i)) g≤M+Q:=(O.triangle _ (p.v j) _).trans (Nat.add_le_add at_j ng)
  exact ⟨φ g,⟨g,hg,rfl⟩,(D.triangle (a.v i) (φ (s (a.v i))) (φ g)).trans (Nat.add_le_add (close _) ((lip _ _).trans (Nat.mul_le_mul_left _ near)))⟩

#print axioms marked_orbits
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development
