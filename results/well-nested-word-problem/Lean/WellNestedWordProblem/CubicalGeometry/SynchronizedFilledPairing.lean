import WellNestedWordProblem.CubicalGeometry.ActualBoundaryCovers
import WellNestedWordProblem.CubicalGeometry.RefinedBoundaryFibers
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryPairing
import WellNestedWordProblem.CubicalGeometry.FilledFreshEdges

/-! Choose regular sheet factors using the synchronized chamber
kernels. Every refined boundary over a reference then has
exactly the same ambient stabilizer, so the actual fibres pair. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.CubicalGeometry.Gluing
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3100000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Wall" => (filledWallOfGerm disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeSynchronizedFilledPairing : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeSynchronizedFilledPairing : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeSynchronizedFilledPairing : MulAction Quo W := filledWallAction disc K loops

theorem synchronized_filled_boundary_pairing [Finite U] [MulAction Quo Z] {B : Graded V} {k : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (S : FilledColorCut disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (labels : ∀ (g : Quo) w,label (g • w)=g • label w)
    (moves : ∀ (g : Quo) a b,b∈N a ↔ g • b∈N (g • a))
    (colours : ∀ (g : Quo) (x : V×U) (e : E),Src e=x.1 →
      Same N (k+1) (paint (g • x.1,D.perm g x.1 x.2)) (fun z=>paint x (g⁻¹ • z)) (label (Wall (g • e))))
    (balance : FilledFaceCounts disc K loops label N (k+1) (k+1) paint)
    (L : LocalFamily seeds) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
    letI := filledColorBoundaryAction disc K loops P label paint j D
    letI := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
    ∀ (J : ∀ c : Orbit Quo (SheetRegions P.liftedEdge),FiniteIndexNormalSubgroup (MulAction.stabilizer Quo c.out))
      (M : ∀ R : Orbit Quo (Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))),
        FiniteIndexNormalSubgroup (MulAction.stabilizer Quo R.out)),
      (∀ b,ambientCoverKernel Quo J (filledBoundaryRegion disc K loops P label paint j b)⊓
        MulAction.stabilizer Quo b=ambientCoverKernel Quo M (filledBoundaryReference disc K loops P label N k paint j b)) →
      ∃ (d : ℕ),0<d ∧ ∃ F : FilledChamberFactor disc K loops P label paint D (Fin d),
        let P' := P.withConstantFactor (Fin d)
        let paint' := filledFactorPaint disc K (R:=Fin d) paint
        let D' := filledFactorDynamics disc K loops P label paint D F
        letI := filledColorBoundaryAction disc K loops P' label paint' j D'
        (∀ (g : Quo) x s,F.lift g x s=s ↔
          vertexCocycle Quo g (sheetRegion P.liftedEdge x)∈
            (J (vertexClass Quo (sheetRegion P.liftedEdge x))).toSubgroup) ∧
        ∃ A : FilledBoundaryMatching disc K loops P' label N k paint' j,
          ∀ (g : Quo) b e,A.join (g • b,e)=(g • (A.join (b,e)).1,(A.join (b,e)).2) := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
  intro J M agrees
  obtain ⟨d,positive,lift,one,product,constant,fixed⟩ := regular_chamber_refinement P.liftedEdge
    (fun g {_ _}=>D.preserves g) (fun {_ _}=>P.lifted_edge_symm)
    (sheet_site_orbit_bank D.perm D.one D.mul (filled_vertices_have_finite_orbit_bank disc K L)) J
  let F : FilledChamberFactor disc K loops P label paint D (Fin d) :=
    ⟨lift,one,product,fun g {_ _}=>constant g _ _⟩
  let P' := P.withConstantFactor (Fin d)
  let paint' := filledFactorPaint disc K (R:=Fin d) paint
  let D' := filledFactorDynamics disc K loops P label paint D F
  let _ := filledColorBoundaryAction disc K loops P' label paint' j D'
  let X := FilledColorBoundary disc K loops P label paint j
  let Y := FilledColorBoundary disc K loops P' label paint' j
  let old := forgetFilledFactorBoundary disc K loops P label paint j (R:=Fin d)
  let ref := filledBoundaryReference disc K loops P label N k paint j
  let ref' := filledBoundaryReference disc K loops P' label N k paint' j
  let chamber := filledBoundaryRegion disc K loops P label paint j
  refine ⟨d,positive,F,fixed,?_⟩
  have stabilizers (g : Quo) (b : Y) :
      g • b=b ↔ g∈ambientCoverKernel Quo M (ref' b) := by
    let p := b.property.choose.val.2
    let v := oldFilledSite disc K p
    have place : chamber (old b)=sheetRegion P.liftedEdge v := Subtype.ext rfl
    have read : ref' b=ref (old b) := filled_factor_boundary_reference disc K loops P label N paint j S b
    have eq := refined_boundary_stabilizer_iff disc K loops P label paint j D F g b
    change (g • b=b ↔ g • old b=old b ∧ lift g v p.2.2=p.2.2) at eq
    rw [read,←agrees (old b)]
    constructor
    · intro keeps
      obtain ⟨onOld,onFactor⟩ := eq.mp keeps
      have fixes : g • chamber (old b)=chamber (old b) :=
        Subtype.ext (congrArg (fun z : X=>z.val.1) onOld)
      have mem : g∈ambientCoverKernel Quo J (sheetRegion P.liftedEdge v) :=
        (mem_ambient_cover_kernel Quo J _ _ (show g • sheetRegion P.liftedEdge v=sheetRegion P.liftedEdge v
          from by rwa [←place])).mpr ((fixed g v p.2.2).mp onFactor)
      refine ⟨?_,onOld⟩
      change g∈ambientCoverKernel Quo J (chamber (old b))
      rw [place]
      exact mem
    · rintro ⟨keeps,onOld⟩
      have mem : g∈ambientCoverKernel Quo J (sheetRegion P.liftedEdge v) := by
        rw [←place]
        exact keeps
      have on := ambient_cover_kernel_le Quo J _ mem
      exact eq.mpr ⟨onOld,(fixed g v p.2.2).mpr ((mem_ambient_cover_kernel Quo J _ _ on).mp mem)⟩
  let S' := filledFactorCut disc K loops (R:=Fin d) P label N paint j S
  have refNatural := filled_boundary_reference_moves disc K loops P' label N k paint' j D'
    S'.geometry S'.embed S'.radius S'.near (fun {_ _}=>S'.higher) (fun {_ _}=>S'.matched) labels moves
    (fun g x e read=>colours g (oldFilledSite disc K x) e read)
  have groupLocal (R : Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))) :
      ∃ U : FiniteIndexNormalSubgroup (MulAction.stabilizer Quo R),
        ∀ (g : MulAction.stabilizer Quo R) (b : Y),ref' b=R → (g.val • b=b ↔ g∈U.toSubgroup) := by
    refine ⟨coverKernelAt Quo M R,?_⟩
    intro g b atR
    rw [stabilizers g.val b,atR]
    constructor
    · rintro ⟨a,ha,read⟩
      exact (Subtype.ext read : a=g) ▸ ha
    · intro mem
      exact ⟨g,mem,rfl⟩
  obtain ⟨join,invol,same,action,sides,bits⟩ := pair_filled_boundaries disc K loops P' label N paint' j S' D'
    (filled_factor_face_counts disc K loops label N (k+1) paint balance) refNatural groupLocal
  exact ⟨⟨join,invol,same,sides,bits⟩,action⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.synchronized_filled_boundary_pairing
