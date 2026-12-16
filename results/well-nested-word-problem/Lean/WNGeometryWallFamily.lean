import WNGeometryWallQuasiconvexity

/-! The resulting finite list of wall orbits: their actual unordered
stabilizers are quasiconvex and virtually free, their translates form
a discrete wallspace, and a wall separates the endpoints of every
ordinary geodesic whose two ends escape one prescribed coset neighbourhood. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem separating_wall_data (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) :
    ∃H:Subgroup G,(∃Q,IsQuasiconvex m H Q) ∧ FreeSub H ∧ ∃w:Nat,∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) ∧
      (∀o,¬Neighborhood m (·∈H) w o →
        (Outer (Subtype.val:RipsLetter m (2*C+1)→G) (Neighborhood m (·∈H) w) o:Set G)∈orbits seeds) ∧
      (∀a:Arc (wordDistance m),∀i≤a.n,a.v i=1 →
        ¬WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m (2*C+1)→G))
          (fun x=>¬Neighborhood m (·∈H) w x) a.last a.first) ∧
      ∀a:Arc (wordDistance m),∀i≤a.n,
        ¬Neighborhood m (·∈H) w ((a.v i)⁻¹*a.last) →
        ∃U∈orbits seeds,changes a.first a.last U := by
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
  refine ⟨H,⟨Q,qc⟩,free,w,seeds,?_,discrete,whole,block,?_⟩
  · intro U hu
    obtain ⟨o,high,rfl⟩ := known U hu
    have cover := (wall_finite_index_almost_invariant rm low (·∈H) sg preserve 1 o one high rs cov).1
    exact full_stabilizer m C hyp H qc free _ (finite o high) cover
  · intro a i hi last
    let z := a.v i
    let s := translateArc m z⁻¹ a
    have si : s.v i=1 := by change (a.v i)⁻¹*a.v i=1; group
    let U : Set G := Outer (Subtype.val:RipsLetter m R→G) low s.last
    have member : U∈orbits seeds := whole _ last
    have inLast : s.last∈U := WalkIn.nil last
    have notFirst : s.first∉U := block s i hi si
    refine ⟨shifted z U,shift_orbit seeds z member,?_⟩
    intro same
    exact notFirst (same.mpr inLast)

theorem separating_wall_family (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) :
    ∃H:Subgroup G,(∃Q,IsQuasiconvex m H Q) ∧ FreeSub H ∧ ∃w:Nat,∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) ∧
      (∀o,¬Neighborhood m (·∈H) w o →
        (Outer (Subtype.val:RipsLetter m (2*C+1)→G) (Neighborhood m (·∈H) w) o:Set G)∈orbits seeds) ∧
      ∀a:Arc (wordDistance m),∀i≤a.n,
        ¬Neighborhood m (·∈H) w ((a.v i)⁻¹*a.last) →
        ∃U∈orbits seeds,changes a.first a.last U := by
  obtain ⟨H,q,f,w,seeds,stabs,discrete,whole,_,sep⟩ :=
    separating_wall_data m P sound big embedded C hyp B bottleneck
  exact ⟨H,q,f,w,seeds,stabs,discrete,whole,sep⟩

#print axioms separating_wall_family
end WellNestedWordProblem.Geometry.Walls
