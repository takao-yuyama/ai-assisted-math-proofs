import WellNestedWordProblem.MalnormalSpecialQuotients.InducedChartAtVertex
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteTreePortCharts

/-! Port data on representatives can use any specified transporter.
This allows the original edge bank to be used unchanged at the
midpoint and at each of its two incident primary representatives. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option maxHeartbeats 900000

variable {G V K S : Type} [GroupLaw G] [MulAction G V]
variable {W P : Orbit G V → Type}
variable [∀ i : Orbit G V, MulAction (MulAction.stabilizer G i.out) (W i)]
variable [∀ i : Orbit G V, MulAction (MulAction.stabilizer G i.out) (P i)]
local notation "r" => (Quotient.out : Orbit G V → V)
local notation "Wall" => InducedFamily (G:=G) r W
local notation "Site" => InducedFamily (G:=G) r P
local instance instMulActionInducedFamilyQuotientOrbitRelOut_wNMSQTInducedRepresentativePorts : MulAction G Wall := inducedFamilyAction r W
local instance instMulActionInducedFamilyQuotientOrbitRelOut_wNMSQTInducedRepresentativePorts_1 : MulAction G Site := inducedFamilyAction r P

variable (side : ∀ i, W i → P i → Bool)
variable (natural : ∀ i (h : MulAction.stabilizer G i.out) w x, side i (h • w) (h • x) = side i w x)
variable (sharedSide : K → S → Bool)

structure RepresentativePort {H : Type} [Group H] [MulAction H K] [MulAction H S]
    (source : H →* G) (v : V) where
  index : Orbit G V
  mover : G
  position : mover • r index = v
  subgroupMap : H →* MulAction.stabilizer G index.out
  action_match : ∀ h : H, mover * (subgroupMap h).val = source h * mover
  wall : K ↪ W index
  site : S → P index
  wall_move : ∀ (h : H) k, wall (h • k) = subgroupMap h • wall k
  site_move : ∀ (h : H) x, site (h • x) = subgroupMap h • site x
  reads : ∀ k x, side index (wall k) (site x) = sharedSide k x
  constant : ∀ w ∉ Set.range wall, ∀ x y, side index w (site x) = side index w (site y)

variable {H : Type} [Group H] [MulAction H K] [MulAction H S] {h : H →* G} {v : V}
variable {side sharedSide}
variable (R : RepresentativePort side sharedSide h v)

def RepresentativePort.transportedWall : K ↪ Wall :=
  { toFun := fun k => R.mover • inducedFamilyBase (G:=G) r W R.index (R.wall k)
    inj' := fun _ _ eq => R.wall.injective
      ((inducedFamilyBaseEmbedding (G:=G) W R.index).injective ((MulAction.injective R.mover) eq)) }

def RepresentativePort.transportedSite (x : S) : Site :=
  R.mover • inducedFamilyBaseEmbedding P R.index (R.site x)

theorem RepresentativePort.transported_wall_position (k : K) :
    inducedFamilyVertex (G:=G) r W (R.transportedWall k) = v := by
  change inducedFamilyVertex (G:=G) r W (R.mover • inducedFamilyBase (G:=G) r W R.index (R.wall k)) = v
  exact (induced_family_vertex_moves r W R.mover _).trans
    (congrArg (R.mover • ·) (induced_family_base_at_vertex r W R.index _)) |>.trans R.position

theorem RepresentativePort.transported_site_position (x : S) :
    inducedFamilyVertex (G:=G) r P (R.transportedSite x) = v := by
  change inducedFamilyVertex (G:=G) r P (R.mover • inducedFamilyBase (G:=G) r P R.index (R.site x)) = v
  exact (induced_family_vertex_moves r P R.mover _).trans
    (congrArg (R.mover • ·) (induced_family_base_at_vertex r P R.index _)) |>.trans R.position

theorem RepresentativePort.transported_wall_moves (x : H) (k : K) :
    R.transportedWall (x • k) = h x • R.transportedWall k := by
  change R.mover • inducedFamilyBase (G:=G) r W R.index (R.wall (x • k)) =
    h x • (R.mover • inducedFamilyBase (G:=G) r W R.index (R.wall k))
  rw [R.wall_move, ←induced_family_base_moves (G:=G) r W R.index, ←mul_smul, ←mul_smul, R.action_match]

theorem RepresentativePort.transported_site_moves (x : H) (k : S) :
    R.transportedSite (x • k) = h x • R.transportedSite k := by
  change R.mover • inducedFamilyBase (G:=G) r P R.index (R.site (x • k)) =
    h x • (R.mover • inducedFamilyBase (G:=G) r P R.index (R.site k))
  rw [R.site_move, ←induced_family_base_moves (G:=G) r P R.index, ←mul_smul, ←mul_smul, R.action_match]

include natural in
theorem RepresentativePort.transported_reads (k : K) (x : S) :
    inducedFamilySign (G:=G) r side (R.transportedWall k) (R.transportedSite x) = sharedSide k x := by
  change inducedFamilySign (G:=G) r side
    (R.mover • inducedFamilyBaseEmbedding W R.index (R.wall k))
    (R.mover • inducedFamilyBaseEmbedding P R.index (R.site x)) = _
  rw [induced_family_sign_moves r side natural]
  exact (induced_family_sign_in_one_position r side R.index (QuotientGroup.mk 1) _ _).trans (R.reads k x)

include natural in
theorem RepresentativePort.transported_constant (w : Wall) (position : inducedFamilyVertex (G:=G) r W w = v)
    (outside : w ∉ Set.range R.transportedWall) (x y : S) :
    inducedFamilySign (G:=G) r side w (R.transportedSite x) =
      inducedFamilySign (G:=G) r side w (R.transportedSite y) := by
  have back : inducedFamilyVertex (G:=G) r W (R.mover⁻¹ • w) = r R.index := by
    rw [induced_family_vertex_moves, position]
    exact (congrArg (R.mover⁻¹ • ·) R.position.symm).trans (inv_smul_smul _ _)
  obtain ⟨w₀, reads⟩ := (induced_family_over_representative W R.index _).mp back
  have forward : w = R.mover • inducedFamilyBaseEmbedding W R.index w₀ := by
    rw [reads, smul_inv_smul]
  have outside₀ : w₀ ∉ Set.range R.wall := by
    rintro ⟨k,rfl⟩
    exact outside ⟨k,forward.symm⟩
  rw [forward]
  change inducedFamilySign (G:=G) r side (R.mover • inducedFamilyBaseEmbedding W R.index w₀)
    (R.mover • inducedFamilyBaseEmbedding P R.index (R.site x)) =
      inducedFamilySign (G:=G) r side (R.mover • inducedFamilyBaseEmbedding W R.index w₀)
        (R.mover • inducedFamilyBaseEmbedding P R.index (R.site y))
  rw [induced_family_sign_moves r side natural, induced_family_sign_moves r side natural]
  change inducedFamilySign (G:=G) r side ⟨R.index,QuotientGroup.mk 1,w₀⟩
    ⟨R.index,QuotientGroup.mk 1,R.site x⟩ =
      inducedFamilySign (G:=G) r side ⟨R.index,QuotientGroup.mk 1,w₀⟩ ⟨R.index,QuotientGroup.mk 1,R.site y⟩
  rw [induced_family_sign_in_one_position, induced_family_sign_in_one_position]
  exact R.constant w₀ outside₀ x y

variable (side sharedSide)

def edgePortDatumFromRepresentativePorts (a b : V)
    (wallAction : MulAction (edgeGroup G a b) K) (siteAction : MulAction (edgeGroup G a b) S)
    (inhabited : Nonempty S)
    (L : letI := wallAction; letI := siteAction; RepresentativePort side sharedSide (edgeGroup G a b).subtype a)
    (R : letI := wallAction; letI := siteAction; RepresentativePort side sharedSide (edgeGroup G a b).subtype b) :
    EdgePortDatum (G:=G) (inducedFamilyVertex (G:=G) r W) (inducedFamilyVertex (G:=G) r P)
      (inducedFamilySign (G:=G) r side) a b := by
  let _ := wallAction
  let _ := siteAction
  exact {
    Walls := K
    Sites := S
    sites := inhabited
    wallAction := wallAction
    siteAction := siteAction
    leftWall := L.transportedWall
    rightWall := R.transportedWall
    leftSite := L.transportedSite
    rightSite := R.transportedSite
    leftWall_at := L.transported_wall_position
    rightWall_at := R.transported_wall_position
    leftSite_at := L.transported_site_position
    rightSite_at := R.transported_site_position
    leftWall_moves := L.transported_wall_moves
    rightWall_moves := R.transported_wall_moves
    leftSite_moves := L.transported_site_moves
    rightSite_moves := R.transported_site_moves
    shared := fun k x => (L.transported_reads natural k x).trans (R.transported_reads natural k x).symm
    left_constant := L.transported_constant natural
    right_constant := R.transported_constant natural }

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.edgePortDatumFromRepresentativePorts
