import WNGeometryDualCubes
import WNGeometryWallSystem

/-! A uniform ordinary ball witnesses the entirety of a cube up to
translation. Finite patterns at the identity then give finitely many
cube orbits and a uniform bound on their numbers of vertices. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)} {A:Axes G J I}

private theorem thick_convex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (U:Set G) (Q:Nat) (qc:SetConvex (wordDistance m) U Q) :
    SetConvex (wordDistance m) {x | NearSet (wordDistance m) 1 x U} (3*1+C+Q) := by
  intro a start finish i hi
  obtain ⟨v,hv,dist⟩ := thick_arc m C hyp U Q qc 1 a start finish i hi
  exact ⟨v,⟨v,hv,by rw [(wordDistance m).refl]; omega⟩,dist⟩

theorem uniform_cube_center (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (Q:Nat) (half:∀U∈orbits seeds,SetConvex (wordDistance m) U Q) :
    ∃R:Nat,∀c:Finset (Orientation seeds),IsDualCube c →
      (∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v) → ∃x:G,∀v∈c,Core m v R x := by
  classical
  let O := wordDistance m
  let Q' := 3*1+C+Q
  let R := 2*(Q'+2*C+1)+8*C+Q'
  refine ⟨R+1,?_⟩
  intro c cube reach
  let N (U:Set G) : Set G := fun x=>NearSet O 1 x U
  let F := N '' used c
  have bounded (v:{v:Orientation seeds // v∈c}) : ∃R,Core m v.val R 1 := by
    obtain ⟨path⟩ := reach v v.property
    exact core_at_base m v.val (walk_bound path.reverse).1
  choose width near using bounded
  let M := (c.toList.attach.map (fun v=>width ⟨v.val,Finset.mem_toList.mp v.property⟩)).sum
  have cap (v:Orientation seeds) (hv:v∈c) : width ⟨v,hv⟩≤M := by
    apply List.single_le_sum (fun x _=>Nat.zero_le x)
    exact List.mem_map.mpr ⟨⟨v,Finset.mem_toList.mpr hv⟩,by simp,rfl⟩
  obtain ⟨x,center⟩ := coarse_helly m C hyp F Q' (by
    rintro _ ⟨U,⟨v,hv,sel⟩,rfl⟩; exact thick_convex m C hyp U Q (half U (v.contained sel))) (by
    rintro _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩; exact cube_near_pairs m cube hU hV) (by
    refine ⟨M,?_⟩
    rintro _ ⟨U,⟨v,hv,sel⟩,rfl⟩
    obtain ⟨p,hp,dp⟩ := near ⟨v,hv⟩ U sel
    exact ⟨p,⟨p,hp,by rw [O.refl]; omega⟩,dp.trans (cap v hv)⟩)
  refine ⟨x,?_⟩
  intro v hv U hu
  obtain ⟨p,⟨y,hy,py⟩,xp⟩ := center (N U) ⟨U,⟨v,hv,hu⟩,rfl⟩
  exact ⟨y,hy,(O.triangle x p y).trans (Nat.add_le_add xp py)⟩

open Classical in
/-- A finite list of finite vertex sets contains a translate of every
cubical cell in the principal component of the orientation graph. -/
theorem finite_cube_orbits (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite)
    (Q:Nat) (half:∀U∈orbits seeds,SetConvex (wordDistance m) U Q) :
    ∃reps:Finset (Finset (Orientation seeds)),∀c:Finset (Orientation seeds),IsDualCube c →
      (∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v) →
      ∃g:G,c.image (translateChoice g)∈reps := by
  classical
  obtain ⟨R,witness⟩ := uniform_cube_center m C hyp Q half
  let F := (finite_core_choices m seeds disc R).toFinset
  refine ⟨F.powerset,?_⟩
  intro c cube all
  obtain ⟨x,atcenter⟩ := witness c cube all
  refine ⟨x⁻¹,Finset.mem_powerset.mpr ?_⟩
  rintro v mem
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
  apply (finite_core_choices m seeds disc R).mem_toFinset.mpr
  simpa using core_transport m x⁻¹ x u R (atcenter u hu)

open Classical in
theorem marked_grammar_cocompact (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K) :
    ∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∀v:Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) v →
        (∃Q,IsQuasiconvex m (orientationStabilizer v) Q) ∧ FreeSub (orientationStabilizer v)) ∧
      ∃reps:Finset (Finset (Orientation seeds)),∀c:Finset (Orientation seeds),IsDualCube c →
        (∀v∈c,(dualGraph seeds).Reachable (principal seeds 1) v) →
        ∃g:G,c.image (translateChoice g)∈reps := by
  classical
  obtain ⟨⟨B,bottleneck⟩,embedded,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨H,⟨P₀,qH⟩,hf,w,seeds,stabs,⟨Q,half⟩,disc,whole,block⟩ :=
    quasiconvex_wall_data m P sound big embedded C hyp B bottleneck
  refine ⟨seeds,stabs,?_,finite_cube_orbits m C hyp disc Q half⟩
  intro v reach
  obtain ⟨R,conv⟩ := vertex_quasiconvex m C hyp disc Q half v reach
  exact ⟨⟨R,conv⟩,fixed_quasiconvex_subgroup m C hyp H P₀ qH hf w (2*C+1) (by omega)
    seeds whole block v reach _ le_rfl R conv⟩

#print axioms marked_grammar_cocompact
end WellNestedWordProblem.Geometry.Walls
