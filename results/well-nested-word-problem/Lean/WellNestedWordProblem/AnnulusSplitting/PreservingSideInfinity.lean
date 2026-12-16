import WellNestedWordProblem.AnnulusSplitting.PreservingSupport
import WellNestedWordProblem.AnnulusSplitting.BoundaryTracking

/-! A point at infinity off the poles of the quotient period forces
infinitely many vertices in the projected side. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingSideInfinity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)
local notation "O" => Geometry.wordDistance m

set_option maxHeartbeats 1500000 in
omit [Fintype V] in
/-- Labels tracking an ideal ray in finitely many cyclic cosets place
the ray at a uniformly bounded distance from the cyclic subgroup. -/
theorem mem_cyclic_limitSet_of_tracking_finite_projected_vertices
    {g : G} {E : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (finite : ((identityGraphToCoset v g) '' E).Finite) {x : X}
    (tracking : ∃ R : ℕ, ∀ n : ℕ, ∃ y ∈ E, (O).d ((repr x).pt n) y.2.out ≤ R) :
    x ∈ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers g) := by
  classical
  let F := finite.toFinset
  let B := F.sup (fun z => (O).d 1 z.2.out)
  obtain ⟨R, near⟩ := tracking
  refine ⟨R + B, fun n => ?_⟩
  obtain ⟨y, belongs, close⟩ := near n
  let z := identityGraphToCoset v g y
  have inF : z ∈ F := finite.mem_toFinset.mpr ⟨y, belongs, rfl⟩
  have rep : Geometry.Schreier.vertex (1 : G) y.2.out = y.2 := Quotient.out_eq y.2
  have same : Geometry.Schreier.vertex g z.2.out = Geometry.Schreier.vertex g y.2.out :=
    (show Geometry.Schreier.vertex g z.2.out = z.2 from Quotient.out_eq z.2).trans
      (congrArg (identityCosetToCoset g) rep.symm)
  obtain ⟨k, label⟩ := (Geometry.Schreier.same_coset g z.2.out y.2.out).mp same
  have agreed : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have periodSets := congrArg (fun inst : Group G => letI := inst; (Subgroup.zpowers g : Set G)) agreed
  have inPeriod : g ^ k ∈ (letI := Geometry.Electric.Combing.toGroup G; (Subgroup.zpowers g : Set G)) :=
    periodSets.symm ▸ (show g ^ k ∈ Subgroup.zpowers g from Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩)
  have sameLabel : (letI := Geometry.Electric.Combing.toGroup G; g ^ k * z.2.out) = g ^ k * z.2.out :=
    congrArg (fun inst : Group G => letI := inst; g ^ k * z.2.out) agreed
  have label' : y.2.out = g ^ k * z.2.out := label.trans sameLabel
  have yz : (O).d y.2.out (g ^ k) = (O).d 1 z.2.out := by
    rw [(O).symm y.2.out, label']
    have invariant := MullerSchupp.CenterGeometry.dist_translate m.norm (g ^ k) 1 z.2.out
    change (O).d ((g ^ k) * 1) ((g ^ k) * z.2.out) = (O).d 1 z.2.out at invariant
    rwa [mul_one] at invariant
  have cap : (O).d 1 z.2.out ≤ B :=
    Finset.le_sup (f := fun z => (O).d 1 z.2.out) inF
  exact ⟨g ^ k, inPeriod, ((O).triangle _ y.2.out _).trans (Nat.add_le_add close (yz.le.trans cap))⟩

set_option maxHeartbeats 1300000 in
/-- The vertex side of the descended preserving orbit is infinite.
A pole of the reference axis tracks vertices already in the initial
open side and is independent of the quotient period. -/
theorem LocallyShortestAxis.preserving_vertexSide_infinite
    {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points) (i : Bool) :
    let S := A.geometricSideOrbit g i
    let π := v.mapTotalSheet (identityCosetToCoset g)
    let U := π '' ⋃ n, S n
    let W := (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹' U
    W.Infinite := by
  let S := A.geometricSideOrbit g i
  let π := v.mapTotalSheet (identityCosetToCoset g)
  let U := π '' ⋃ n, S n
  let W := (fun x : V × Geometry.Schreier.Vertex g => (fiberAtVertex v g x.1 x.2).val) ⁻¹' U
  have included : (identityGraphToCoset v g) '' A.vertexSide i ⊆ W := by
    rintro _ ⟨y, inside, rfl⟩
    have initial : (fiberAtVertex v 1 y.1 y.2).val ∈ S 0 := by
      change _ ∈ A.geometricSideOrbit g i 0
      rw [A.geometricSideOrbit_zero]
      exact (vertex_mem_cutGeodesicSide_iff v 1 A.positions i y).mpr inside
    exact ⟨(fiberAtVertex v 1 y.1 y.2).val, mem_iUnion.mpr ⟨0, initial⟩, rfl⟩
  change ¬ W.Finite
  intro finite
  obtain ⟨d, convex⟩ := P.exists_quasiconvex δ hyp
  have ideal := A.poles_subset_idealSide P ambient dim δ hyp i (mem_insert _ _ : P.positive ∈ P.points)
  have near := (mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ d hyp convex
    A.finiteCut A.edge i P.positive).mp ideal
  have follows := (nearTraceRegion_side_iff_vertex_labels v m A.positions dim i P.positive).mp near
  have onPeriod := mem_cyclic_limitSet_of_tracking_finite_projected_vertices (finite.subset included) follows
  rw [H.limit_eq δ hyp] at onPeriod
  exact Set.disjoint_left.mp apart (mem_insert _ _) onPeriod

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.preserving_vertexSide_infinite
