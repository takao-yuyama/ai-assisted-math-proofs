import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedArtinPortCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedEdgeMidpointWalls

/-! Local wall/site data in the form consumed by induction along
a tree orbit. The boundary site need not be a principal dual vertex
of the edge model, since its distinguished group orbit suffices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup
noncomputable section

structure ProperVertexWallChart {G T : Type} [GroupLaw G] {ev : T → G} (m : Marking ev) where
  W : Type
  U : Type
  wallAction : MulAction G W
  siteAction : MulAction G U
  side : W → U → Bool
  natural : letI := wallAction; letI := siteAction
    ∀ (g : G) w x, side (g • w) (g • x) = side w x
  walls : letI := wallAction
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set W)
  stabilizers : letI := wallAction
    ∀ (w : W), ∃ R, IsQuasiconvex m (MulAction.stabilizer G w) R
  inhabited : Nonempty U
  locallyFinite : ∀ x y, (physicalSeparators side x y).Finite
  proper : letI := siteAction
    ∀ (x : U) r, {g : G | (physicalSeparators side x (g • x)).ncard ≤ r}.Finite

structure VertexBoundaryChart {G H T W U : Type} [GroupLaw G] [Group H]
    {ev : T → G} {m : Marking ev} (P : ProperVertexWallChart m)
    [MulAction H W] [MulAction H U] (f : H →* G) (s : W → U → Bool) where
  wall : W ↪ P.W
  site : U → P.U
  wall_moves : letI := P.wallAction; ∀ (h : H) k, wall (h • k) = f h • wall k
  site_moves : letI := P.siteAction; ∀ (h : H) x, site (h • x) = f h • site x
  reads : ∀ k x, P.side (wall k) (site x) = s k x
  constant : ∀ w ∉ Set.range wall, ∀ x y, P.side w (site x) = P.side w (site y)

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] {E : L → L → Prop}
variable {X : Local E V} {o : V} [MulAction G (sites X o)] [MulAction G I]
variable {δ M : ℕ}
variable (C : I → Set (sites X o)) (active : (a : L) → I → Index E a → Prop)
variable (ir : ∀ a, ¬ E a a) (pack : SpacedArtinCollars X o C active ir δ M)
variable (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y) = (metric X o).d x y)
variable (collars : ∀ (g : G) i (x : sites X o), g • x ∈ C (g • i) ↔ x ∈ C i)
variable (labels : ∀ (g : G) (b c : OccupiedArtinBank X o),
  occupiedBankLabel (moveOccupiedArtinBank ir iso g b) = occupiedBankLabel (moveOccupiedArtinBank ir iso g c) ↔
    occupiedBankLabel b = occupiedBankLabel c)
variable (chosen : ∀ (g : G) i (b : OccupiedArtinBank X o),
  occupiedBankActive active (g • i) (moveOccupiedArtinBank ir iso g b) ↔ occupiedBankActive active i b)
variable (base : sites X o)
local notation "Z" => (fun a => selectedArtinCollarWallGeometry (ir a) δ M C (active a) pack.convex pack.overlap pack.wide)
local notation "Joined" => (ArtinBankWallType (fun a => BankTurnGeometry.wallSetoid (Z a)))
local notation "Classify" => (classifyNativeBank (fun a => BankTurnGeometry.wallSetoid (Z a)))
local notation "Outer" => (orientedOuterWallSign (C:=C) (fun c u=>classParity Classify developedBankSign c base u)
  (selectedTurnSetForWall C active ir pack.convex pack.overlap pack.wide))

variable {T : Type} {ev : T → G} (m : Marking ev)
variable [Finite (Orbit G (sites X o))]
variable (D : ℕ) (hyp : Rips.FourPoint (wordDistance m) D)
variable (balls : ∀ x : sites X o, {y | (metric X o).d x y ≤ 1}.Finite)
variable (cofinite : letI := collarPointAction (G:=G) (fun g i x h => (collars g i x).mpr h)
  Finite (Orbit G (CollarPoints C)))
variable (proper : ∀ x r, {g : G | (metric X o).d x (g • x) ≤ r}.Finite)

def spacedArtinVertexWallChart : ProperVertexWallChart m := by
  let act := artinOuterWallAction C active ir pack.convex pack.overlap pack.wide iso collars labels chosen base
  let _ := act
  have finite := oriented_artin_wall_orbits_finite C active ir pack iso collars labels chosen base balls
  let _ : Finite (Orbit G (Joined × ZMod 2)) := finite
  have bank : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Joined × ZMod 2)) := by
    refine ⟨Orbit G (Joined × ZMod 2), inferInstance, Quotient.out, Set.Subset.antisymm (Set.subset_univ _) ?_⟩
    intro w _
    let k := point G w
    obtain ⟨g, eq⟩ := Quotient.exact (Quotient.out_eq k).symm
    exact ⟨k, ⟨g, Subgroup.mem_top _⟩, eq⟩
  exact {
    W := Joined × ZMod 2
    U := CollaredSites C
    wallAction := act
    siteAction := artinOuterSiteAction C collars
    side := Outer
    natural := artin_outer_oriented_sign_is_natural C active ir pack.convex pack.overlap pack.wide
      iso collars labels chosen base pack.back
    walls := bank
    stabilizers := oriented_artin_wall_stabilizers_quasiconvex C active ir pack iso collars labels chosen base
      m D hyp balls cofinite proper
    inhabited := ⟨Sum.inl base⟩
    locallyFinite := oriented_artin_outer_separators_finite C active ir pack.convex pack.overlap pack.wide base
    proper := artin_outer_oriented_wall_separation_proper C active ir pack.convex pack.overlap pack.wide
      iso collars labels chosen base pack.back pack.J pack.positive (pack.linear base) (proper base) }

variable {H K S : Type} [Group H] [MulAction H K] [MulAction H S]
variable (f : H →* G) (i : I)
variable (fixed : ∀ h : H, f h • i = i)
variable (p : K ↪ PhysicalWall E) (sign : K → sites X o → Bool)
variable (reads : ∀ k (x y : sites X o), sign k x ≠ sign k y ↔
  developedArtinSign (p k) x ≠ developedArtinSign (p k) y)
variable (visible : ∀ k, ∃ x ∈ C i, ∃ y ∈ C i, sign k x ≠ sign k y)
variable (retained : ∀ a (d : DevelopedEdge X o a),
  ¬ active a i (QuotientGroup.mk d.initial.val) ↔ d.physicalWall ∈ Set.range p)
variable (signNat : ∀ (h : H) k x, sign (h • k) (f h • x) = sign k x)
variable (port : S → C i) (t₀ : S)
variable (portNat : ∀ (h : H) x, (port (h • x)).val = f h • (port x).val)
variable (edgeSide : K → S → Bool)

include fixed p reads visible retained signNat t₀ portNat in
set_option maxHeartbeats 1500000 in
theorem spaced_artin_vertex_boundary_chart (match_ : ∀ k x, sign k (port x).val = edgeSide k x) :
    letI := orientedEdgeWallAction (H:=H) (K:=K)
    Nonempty (VertexBoundaryChart
      (spacedArtinVertexWallChart C active ir pack iso collars labels chosen base m D hyp balls cofinite proper)
      f (orientedEdgeWallSide edgeSide)) := by
  let E := spacedArtinVertexWallChart C active ir pack iso collars labels chosen base m D hyp balls cofinite proper
  let _ := orientedEdgeWallAction (H:=H) (K:=K)
  obtain ⟨embed, read, moves, other⟩ :=
    oriented_artin_port_chart C active ir pack.convex pack.overlap pack.wide iso collars labels chosen base
      f i fixed p sign reads visible retained signNat port portNat pack.back pack.hyperbolic t₀
  refine ⟨{
    wall := embed
    site := fun x => Sum.inr ⟨i,port x⟩
    wall_moves := fun h w => moves h w.1.1 w.1.2 w.2
    site_moves := ?_
    reads := ?_
    constant := other }⟩
  · intro h x
    change (Sum.inr ⟨i,port (h • x)⟩ : CollaredSites C) =
      Sum.inr ⟨f h • i,⟨f h • (port x).val,(collars (f h) i (port x).val).mpr (port x).property⟩⟩
    apply congrArg Sum.inr
    apply Sigma.ext (fixed h).symm
    have same (s : sites X o) : s ∈ C i ↔ s ∈ C (f h • i) :=
      iff_of_eq (congrArg (fun j => s ∈ C j) (fixed h).symm)
    exact (Subtype.heq_iff_coe_eq same).mpr (portNat h x)
  · intro k x
    change Outer (embed k) (.inr ⟨i,port x⟩) = orientedEdgeWallSide edgeSide k x
    rw [read]
    simp only [boundarySideWithOrientation, orientedEdgeWallSide, match_]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.spacedArtinVertexWallChart

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.spaced_artin_vertex_boundary_chart
