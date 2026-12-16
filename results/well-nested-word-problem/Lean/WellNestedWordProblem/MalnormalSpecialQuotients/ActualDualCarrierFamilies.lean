import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualWallStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitalSuperconvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralElevationsAction

/-! Construct the translated convex collars in an actual proper
principal dual, with one overlap bound for the entire finite family. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T I : Type} [GroupLaw G] [Fintype I] {ev : T→G} {seeds : List (Set G)}
variable (disc : Discrete seeds)

private theorem principal_ball_finite (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds,Finite (MulAction.stabilizer G x))
    (r : ℕ) : (ball (principal seeds 1) r).Finite := by
  let o : Vertices seeds := ⟨principal seeds 1,.refl _⟩
  let X := (principalGrading seeds).walkGraph
  have neighbourhood (x : Vertices seeds) : {y : Vertices seeds | X.Adj x y}.Finite :=
    principal_dual_finite_neighbors disc family stabs x
  apply ((WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_ball X neighbourhood o r).image Subtype.val).subset
  intro y hy
  let z : Vertices seeds := ⟨y,hy.1⟩
  obtain ⟨p,len⟩ := hy.1.exists_walk_length_eq_dist
  have lift {x y : Orientation seeds} (p : (dualGraph seeds).Walk x y)
      (hx : (dualGraph seeds).Reachable (principal seeds 1) x) :
      ∃ q : X.Walk ⟨x,hx⟩ ⟨y,hx.trans ⟨p⟩⟩,q.length=p.length := by
    induction p with
    | nil => exact ⟨.nil,rfl⟩
    | cons e q ih =>
      obtain ⟨tail,tailLen⟩ := ih (hx.trans e.reachable)
      exact ⟨.cons (show X.Adj ⟨_,hx⟩ ⟨_,hx.trans e.reachable⟩ from e) tail,by
        change tail.length+1=q.length+1
        exact congrArg (·+1) tailLen⟩
  obtain ⟨q,qlen⟩ := lift p o.property
  exact ⟨z,⟨(show X.Walk o z from q),(qlen.trans len).trans_le hy.2⟩,rfl⟩

omit [Fintype I] in
theorem principal_ball_at_vertex_finite (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (o : Vertices seeds) (r : ℕ) : (ball o.val r).Finite :=
  (principal_ball_finite disc family stabs ((dualGraph seeds).dist (principal seeds 1) o.val+r)).subset
    (fun _ hy=>ball_add ⟨o.property,le_rfl⟩ hy)

set_option maxHeartbeats 1200000 in
theorem proper_principal_dual_has_translated_collars (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds,Finite (MulAction.stabilizer G x))
    (P : I→Subgroup G) (Q : I→ℕ) (qc : ∀ i,IsQuasiconvex m (P i) (Q i))
    (almost : ∀ i j (g : G),Infinite (P i⊓(P j).map (MulAut.conj g).toMonoidHom : Subgroup G) →
      i=j ∧ g∈P i) :
    let o := principal seeds 1
    ∃ (D M : ℕ) (R : I→ℕ),
      Rips.FourPoint (regionDistance o) D ∧
      (∀ i,ContainsLines (regionDistance o) (hullRegion (P i) o (R i))) ∧
      (∀ i,orbitRegion (P i) o⊆hullRegion (P i) o (R i)) ∧
      (∀ c : Coset P,SetConvex (regionDistance o) (elevation P o R c) 0) ∧
      (∀ c d : Coset P,c≠d→OverlapBound (regionDistance o) (elevation P o R c) (elevation P o R d) (4*D) M) ∧
      (∀ c : Coset P,∃ B,∀ x∈elevation P o R c,∃ g : G,
        representative P c.label g=c ∧ (dualGraph seeds).dist x.val (translateChoice g o)≤B) := by
  classical
  let _ := vertexAction disc
  let o := principal seeds (1 : G)
  let o' : Vertices seeds := ⟨o,.refl _⟩
  have conn (g : G) : (dualGraph seeds).Reachable o (translateChoice g o) := (g • o').property
  have finite := principal_ball_finite disc family stabs
  obtain ⟨B,hit,_⟩ := finite_vertex_and_edge_orbit_pool disc family
  let F := B.image Subtype.val
  have cocompact (x : Orientation seeds) (hx : (dualGraph seeds).Reachable o x) :
      ∃ g : G,translateChoice g x∈F := by
    obtain ⟨g,h⟩ := hit (⟨x,hx⟩ : Vertices seeds)
    exact ⟨g,Finset.mem_image.mpr ⟨(vertexAction disc).smul g ⟨x,hx⟩,h,rfl⟩⟩
  have fixed : {g : G | translateChoice g o=o}.Finite := by
    apply (principal_metric_action_proper disc family stabs o' 0).subset
    intro g hg
    have move : g • o'=o' := Subtype.ext hg
    change (regionDistance o).d o' (g • o')≤0
    rw [move,(regionDistance o).refl]
  obtain ⟨A,dense⟩ := orbit_dense o conn F cocompact
  obtain ⟨L,lip⟩ := orbit_lipschitz m o conn
  obtain ⟨W,word⟩ := orbit_proper m o conn finite fixed (2*A+1)
  obtain ⟨f,⟨ctrl⟩⟩ := region_control m o A L W conn dense lip word
  obtain ⟨D,hyper⟩ := Tracking.hyperbolic_pullback (region_geodesic o) (OrdinaryHyperbolicity.geodesic m) ctrl C hyp
  choose J close using fun i=>orbit_interval_close m (P i) o C (Q i) A L W hyp (qc i) conn dense lip word
  let R (i : I) := J i+4*D
  have super (i : I) : ContainsLines (regionDistance o) (hullRegion (P i) o (R i)) :=
    (superconvex_core (P i) o D (J i) hyper (close i) (fun h=>conn h.val) finite).1
  have contains (i : I) : orbitRegion (P i) o⊆hullRegion (P i) o (R i) := by
    intro x hx U hull
    exact ⟨x.val,⟨x.val,hx,.refl _,by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩,hull⟩
  obtain ⟨M,disjoint⟩ := elevation_overlap P o m R J close almost conn F cocompact finite fixed (4*D)
  obtain ⟨S,near⟩ := elevation_near P o R J close conn finite
  exact ⟨D,M,R,hyper,super,contains,elevation_convex P o conn R,disjoint,fun c=>⟨S,near c⟩⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.proper_principal_dual_has_translated_collars
