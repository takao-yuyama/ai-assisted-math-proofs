import WNGeometryHalfspaces
import WNGeometryMarkedWalls
import WNGeometryVertexQuasiconvex

/-! The actual exterior components give uniformly quasiconvex halfspaces.
Consequently every stabilizer of a dual vertex in the principal component
is quasiconvex and virtually free, without invoking cubical stabilizer theorems. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem quasiconvex_wall_data (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) :
    ∃H:Subgroup G,(∃Q,IsQuasiconvex m H Q) ∧ FreeSub H ∧ ∃w:Nat,∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∃Q,∀U∈orbits seeds,SetConvex (wordDistance m) U Q) ∧
      (∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) ∧
      (∀o,¬Neighborhood m (·∈H) w o →
        (Outer (Subtype.val:RipsLetter m (2*C+1)→G) (Neighborhood m (·∈H) w) o:Set G)∈orbits seeds) ∧
      (∀a:Arc (wordDistance m),∀i≤a.n,a.v i=1 →
        ¬WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m (2*C+1)→G))
          (fun x=>¬Neighborhood m (·∈H) w x) a.last a.first) := by
  classical
  obtain ⟨H,⟨Q,qc⟩,free,w,block,finite⟩ := ElectricTracking.basepoint_separator m P sound big embedded C hyp B bottleneck
  let R := 2*C+1
  let rm := ripsMarking m R (by dsimp [R]; omega)
  let low := Neighborhood m (·∈H) w
  let rs := MullerSchupp.Treewidth.finiteBall m 1 w
  have sg : MullerSchupp.PathGrowth.SubgroupPredicate (·∈H) := ⟨H.one_mem,fun a b=>H.mul_mem a b,fun a=>H.inv_mem a⟩
  have cov (x) (hx:low x) : ∃h∈H,∃b∈rs,x=h*b := by
    obtain ⟨h,hh,dist⟩ := hx
    refine ⟨h,hh,h⁻¹*x,MullerSchupp.Treewidth.contains_ball m 1 _ w ?_,by group⟩
    change m.norm.len ((1:G)⁻¹*(h⁻¹*x))≤w; change m.norm.len (h⁻¹*x)≤w at dist; simpa using dist
  have transport (h) (hh:h∈H) (x) (hx:low x) : low (h*x) := by
    obtain ⟨k,hk,dist⟩ := hx
    exact ⟨h*k,H.mul_mem hh hk,(MullerSchupp.CenterGeometry.dist_translate m.norm h k x) ▸ dist⟩
  have preserve (h) (hh:h∈H) (x:G) : low (h*x) ↔ low x :=
    ⟨fun inc=>by simpa using transport h⁻¹ (H.inv_mem hh) (h*x) inc,transport h hh x⟩
  have one : low 1 := ⟨1,H.one_mem,by change (wordDistance m).d 1 1≤w; rw [(wordDistance m).refl]; omega⟩
  obtain ⟨seeds,whole,known,discrete⟩ := discrete_wallspace rm low (·∈H) sg preserve 1 one rs cov
  refine ⟨H,⟨Q,qc⟩,free,w,seeds,?_,orbit_halfspaces m seeds ?_,discrete,whole,block⟩
  · intro U hu
    obtain ⟨o,high,rfl⟩ := known U hu
    have cover := (wall_finite_index_almost_invariant rm low (·∈H) sg preserve 1 o one high rs cov).1
    exact full_stabilizer m C hyp H qc free _ (finite o high) cover
  · intro U hu
    obtain ⟨o,high,rfl⟩ := known U hu
    obtain ⟨frontier,pool,bound⟩ := outer_frontier_cover rm low (·∈H) sg preserve 1 o one high rs cov
    exact outer_halfspaces m C R (by dsimp [R]; omega) hyp H Q qc free _ (finite o high) frontier pool bound

theorem marked_grammar_stabilizers (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K) :
    ∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∃Q,∀U∈orbits seeds,SetConvex (wordDistance m) U Q) ∧
      (∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) ∧
      ∀u:Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) u →
        (∃Q,IsQuasiconvex m (orientationStabilizer u) Q) ∧ FreeSub (orientationStabilizer u) := by
  obtain ⟨⟨B,bottleneck⟩,embedded,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨H,⟨P₀,qH⟩,hf,w,seeds,stabs,⟨Q,half⟩,disc,whole,block⟩ :=
    quasiconvex_wall_data m P sound big embedded C hyp B bottleneck
  refine ⟨seeds,stabs,⟨Q,half⟩,disc,?_⟩
  intro u reach
  obtain ⟨R,conv⟩ := vertex_quasiconvex m C hyp disc Q half u reach
  exact ⟨⟨R,conv⟩,fixed_quasiconvex_subgroup m C hyp H P₀ qH hf w (2*C+1) (by omega)
    seeds whole block u reach _ le_rfl R conv⟩

#print axioms marked_grammar_stabilizers
end WellNestedWordProblem.Geometry.Walls
