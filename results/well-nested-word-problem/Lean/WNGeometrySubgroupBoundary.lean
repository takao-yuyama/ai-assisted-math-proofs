import WNGeometryLimitEmbedding
import WNSubgroupMetricBound

/-! All finitely generated subgroups of a group with well-nested word
problem have their intrinsic Gromov boundary embedded as the actual
ambient limit set. Both markings can be chosen arbitrarily. -/
namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WNPlane
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G J T U:Type} [Group G] [Group J] {ev:T→G} {gen:U→J}

theorem subgroup_metric_control (m:Marking ev) (n:Marking gen) (f:J→*G) (inj:Function.Injective f)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}):
    Nonempty (MetricControl (wordDistance n) (wordDistance m) f):=by
  classical
  obtain ⟨P,back⟩:=subgroup_undistorted m n f inj wp
  let L:=n.letters.toFinset.sup (fun t=>m.norm.len (f (gen t)))
  have word (u:List U):m.norm.len (f (read gen u))≤L*u.length:=by
    induction u with
    | nil=>change m.norm.len (f 1)≤L*0;rw [map_one,Nat.mul_zero];exact m.norm.unit.le
    | cons t u ih=>
      change m.norm.len (f (gen t*read gen u))≤L*(u.length+1)
      have cost:m.norm.len (f (gen t))≤L:=Finset.le_sup (f:=fun t=>m.norm.len (f (gen t))) (List.mem_toFinset.mpr (n.all t))
      rw [map_mul,Nat.mul_succ]
      exact (m.norm.mult _ _).trans (by omega)
  refine ⟨⟨L,P,?_,?_⟩⟩
  · intro x y
    obtain ⟨u,spelling,len⟩:=n.shortest (x⁻¹*y)
    have h:=word u
    rw [spelling,len,map_mul,map_inv] at h
    exact h
  · intro x y
    have h:=back (x⁻¹*y)
    change n.norm.len ((1:J)⁻¹*(x⁻¹*y))≤P*(m.norm.len ((1:G)⁻¹*(f (x⁻¹*y)))+1) at h
    change n.norm.len (x⁻¹*y)≤P*(m.norm.len ((f x)⁻¹*f y)+1)
    simpa only [inv_one,one_mul,map_mul,map_inv] using h

theorem subgroup_boundary_homeomorph (m:Marking ev) (n:Marking gen) (f:J→*G) (inj:Function.Injective f)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}):
    Nonempty (Boundary (wordDistance n) (1:J)≃ₜorbitLimit m f):=by
  obtain ⟨ctrl⟩:=subgroup_metric_control m n f inj wp
  obtain ⟨C,hyp⟩:=(geometric_conclusions m wp).1
  have sub:=subgroup_word_problem (val:=gen) (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) n.letters n.all f inj (map_one f) (map_mul f) wp
  obtain ⟨K,sHyp⟩:=(geometric_conclusions n sub).1
  exact boundary_orbit_homeomorph m n C K hyp sHyp ctrl (map_one f)

#print axioms subgroup_boundary_homeomorph
end WellNestedWordProblem.Classification
