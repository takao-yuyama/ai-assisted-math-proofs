import WellNestedWordProblem.CubicalGeometry.FilledWordMarking
import WellNestedWordProblem.CubicalGeometry.FilledCoorientations
import WellNestedWordProblem.CubicalGeometry.FilledFiniteDimension
import WellNestedWordProblem.CubicalGeometry.FilledWallStabilizers
import WellNestedWordProblem.CubicalGeometry.AgolWallColorLaw
import WellNestedWordProblem.CubicalGeometry.WallOrbitNeighborhoods

/-! The actual walls of a filled graph supply the inputs to
the wall colouring law. The wall fixing conditions preserve
both coorientations, and the law colours every pair of walls
whose supports are within the chosen distance. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.CubicalGeometry.WallColoring MeasureTheory
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (Orbit vertex quotientGraph)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal]
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "U" => (FilledOrientedWall disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Forget" => (unorientedFilledWall disc K loops)
local notation "Other" => (filledWallComplement disc K loops)
local notation "Proximity" => (filledWallProximity disc K loops)
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledWallColourQuotient : MulAction Q U := filledOrientedWallAction disc K loops
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledWallColourQuotient : MulAction Q W := filledWallAction disc K loops

theorem filled_wall_color_quotient_neighborhoods
    (fill : SpecialModelFilling) (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (r : ℕ) (set : Finset Q) :
    letI := WNPlane.projectLaw Q
    ∀ {ev : T→Q} (m : Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C →
    (∀ w : W,VirtualFiniteSpecialModel (MulAction.stabilizer Q w)) →
    ∃ (A : Type) (law : GroupLaw A),letI := law
      ∃ (π : Q→*A) (sur : Function.Surjective π),letI := WellNestedWordProblem.CubicalGeometry.OrbitActions.induced (X:=W) π sur
        Set.InjOn π (set : Set Q) ∧ (∀ x∈π.ker,IsOfFinOrder x→x=1) ∧
        (∀ k∈π.ker,∀ u : U,k • Forget u=Forget u → k • u=u) ∧
        (∃ (B : Type) (gen : B→A) (mark : Marking gen) (δ : ℕ),Rips.FourPoint (wordDistance mark) δ) ∧
        (∀ u : W,Finite ((MulAction.stabilizer Q u).map π)) ∧
        ∃ N : Orbit π.ker W → Finset (Orbit π.ker W),
          (∀ u v,v∈N u ↔ (quotientGraph π.ker (Proximity r)).Adj u v) ∧
          (∀ u v,(Proximity r).Adj u v → vertex π.ker v∈N (vertex π.ker u)) ∧
          (∀ (a : A) u v,a • v∈N (a • u) ↔ v∈N u) ∧
          ∃ n : ℕ,∃ μ : ProbabilityMeasure (Orbit π.ker W→Fin (n+1)),
            (∀ a : A,μ.map (InvariantGraphColoring.permute (MulAction.toPerm a))=μ) ∧
            ∀ᵐ c ∂μ.toMeasure,∀ u v,v∈N u → c u≠c v := by
  classical
  let _ : GroupLaw Q := WNPlane.projectLaw Q
  intro ev m C hyp special
  let _ : Countable W := filled_walls_countable disc K loops images L geometry embed
  obtain ⟨I,finite,rep,hasBank⟩ := filled_walls_have_finite_orbit_bank disc K loops L
  let _ : Finite I := finite
  let _ := Fintype.ofFinite I
  have hits (w : W) : ∃ i : I,∃ g : Q,g • w=rep i := by
    have member : w∈orbitBank (⊤ : Subgroup Q) rep := hasBank.symm ▸ Set.mem_univ _
    obtain ⟨i,g,eq⟩ := member
    exact ⟨i,g.val⁻¹,(eq ▸ inv_smul_smul g.val (rep i))⟩
  have oriented (i : I) : ∃ u : U,Forget u=rep i := Quotient.mk_surjective (rep i)
  choose chooseSide same using oriented
  let H (i : I) := MulAction.stabilizer Q (Forget (chooseSide i))
  let N (i : I) : Subgroup (H i) := filledCoorientationSubgroup disc K loops (chooseSide i)
  let _ (i : I) : (N i).FiniteIndex := filled_coorientation_subgroup_finite_index disc K loops (chooseSide i)
  have reps (w : W) : ∃ i : I,∃ g : Q,g • w=Forget (chooseSide i) := by
    obtain ⟨i,g,hg⟩ := hits w
    exact ⟨i,g,hg.trans (same i).symm⟩
  obtain ⟨F,near⟩ := filled_wall_proximity_has_finite_edge_orbits disc K loops geometry embed L images r
  have qc (i : I) : ∃ M,WellNestedWordProblem.Geometry.Quasiconvex.SetConvex (wordDistance m) (H i : Set Q) M :=
    filled_wall_stabilizers_quasiconvex disc K loops geometry embed L images (wordDistance m) C hyp
      (OrdinaryHyperbolicity.geodesic m) (MullerSchupp.CenterGeometry.dist_translate m.norm) (marked_unit_ball_finite m) _
  have colour := @CubicalGeometry.WallColoring.wall_quotient_coloring Q T I W (WNPlane.projectLaw Q) inferInstance ev
  unfold WellNestedWordProblem.Geometry.Quasiconvex.IsQuasiconvex at colour
  rw [show @Electric.Combing.toGroup Q (WNPlane.projectLaw Q) = (inferInstance : Group Q) from Group.ext rfl] at colour
  obtain ⟨A,law,next⟩ := @colour (filledWallAction disc K loops) inferInstance
    fill m C hyp (fun i=>Forget (chooseSide i)) reps (Proximity r) F
    near (filled_wall_proximity_moves disc K loops r) qc (fun i=>special (Forget (chooseSide i))) N
    (fun i=>filled_coorientation_subgroup_finite_index disc K loops (chooseSide i)) set
  let _ := law
  obtain ⟨π,sur,hyper,finiteRep,deep,inj,torsion,n,μ,invariant,legal⟩ := next
  let _ := WellNestedWordProblem.CubicalGeometry.OrbitActions.induced (X:=W) π sur
  have finiteAll (w : W) : Finite ((MulAction.stabilizer Q w).map π) := by
    obtain ⟨i,g,hit⟩ := reps w
    have moved := (WellNestedWordProblem.CubicalGeometry.OrbitActions.move π sur g w).trans (congrArg (vertex π.ker) hit)
    let _ : Finite (MulAction.stabilizer A (vertex π.ker (Forget (chooseSide i)))) := by
      rw [WellNestedWordProblem.CubicalGeometry.OrbitActions.stabilizer π sur]
      exact finiteRep i
    let e := MulAction.stabilizerEquivStabilizer moved.symm
    rw [←WellNestedWordProblem.CubicalGeometry.OrbitActions.stabilizer π sur]
    exact Finite.of_injective e e.injective
  have separate := CubicalGeometry.WallColoring.almost_everywhere_proper_wall_colors_separate π (Proximity r) μ legal
  obtain ⟨M,member,natural⟩ := CubicalGeometry.WallColoring.wall_orbit_neighborhoods π (Proximity r) sur
    (filled_wall_proximity_moves disc K loops r) separate F near finiteAll
  refine ⟨A,law,π,sur,inj,torsion,
    filled_wall_kernel_preserves_coorientations disc K loops π chooseSide reps deep,hyper,finiteAll,
    M,member,fun x y h => wall_orbit_member_of_nearby π (Proximity r) M member separate h,
    natural,n,μ,invariant,?_⟩
  filter_upwards [legal] with c hc
  exact CubicalGeometry.WallColoring.wall_orbit_color_proper_of_pullback π (Proximity r) M member c hc

theorem filled_wall_color_quotient
    (fill : SpecialModelFilling) (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (r : ℕ) (set : Finset Q) :
    letI := WNPlane.projectLaw Q
    ∀ {ev : T→Q} (m : Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C →
    (∀ w : W,VirtualFiniteSpecialModel (MulAction.stabilizer Q w)) →
    ∃ (A : Type) (law : GroupLaw A),letI := law
      ∃ (π : Q→*A) (sur : Function.Surjective π),letI := WellNestedWordProblem.CubicalGeometry.OrbitActions.induced (X:=W) π sur
        Set.InjOn π (set : Set Q) ∧ (∀ x∈π.ker,IsOfFinOrder x→x=1) ∧
        (∀ k∈π.ker,∀ u : U,k • Forget u=Forget u → k • u=u) ∧
        ∃ n : ℕ,∃ μ : ProbabilityMeasure (Orbit π.ker W→Fin (n+1)),
          (∀ a : A,μ.map (InvariantGraphColoring.permute (MulAction.toPerm a))=μ) ∧
          ∀ᵐ c ∂μ.toMeasure,∀ u v,(Proximity r).Adj u v → c (vertex π.ker u)≠c (vertex π.ker v) := by
  let _ : GroupLaw Q := WNPlane.projectLaw Q
  intro ev m C hyp special
  obtain ⟨A,law,descend⟩ := filled_wall_color_quotient_neighborhoods disc K loops fill geometry embed L images r set m C hyp special
  let _ := law
  obtain ⟨π,sur,inj,torsion,orient,_,_,N,_,near,_,n,μ,inv,proper⟩ := descend
  refine ⟨A,law,π,sur,inj,torsion,orient,n,μ,inv,?_⟩
  filter_upwards [proper] with c capable
  exact fun x y edge=>capable _ _ (near x y edge)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_color_quotient_neighborhoods

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_color_quotient
