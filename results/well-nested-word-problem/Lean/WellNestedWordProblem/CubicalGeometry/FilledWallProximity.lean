import WellNestedWordProblem.CubicalGeometry.FilledWallSupportConvex

/-! The proximity graph of filled walls has finitely many
orbits of vertices and of ordered adjacent pairs. This uses
local finiteness of the filled vertex graph and the exact
description of a supporting vertex by a crossing germ. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients
attribute [local instance] Electric.Combing.toGroup
noncomputable section
open scoped Pointwise Classical

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "D" => (filledMetric disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Support" => (filledWallSupport disc K loops)

local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledWallProximity : MulAction (G⧸K) V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledWallProximity : MulAction (G⧸K) W := filledWallAction disc K loops
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledWallProximity : MulAction (G⧸K) (FilledOrbitGerm disc K) := filledGermGroupAction disc K

theorem filled_vertices_have_finite_orbit_bank (L : LocalFamily seeds) :
    HasOrbitBank (⊤ : Subgroup (G⧸K)) (Set.univ : Set V) := by
  let _ := vertexAction disc
  let I := (r : L.cells)×r.val
  let place (i : I) : Vertices seeds := ⟨i.2.val,(L.good _ i.1.property).2 _ i.2.property⟩
  refine ⟨I,inferInstance,fun i=>filledVertex disc K (place i),?_⟩
  ext v
  constructor
  · exact fun _=>Set.mem_univ _
  · intro _
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
    obtain ⟨g,member⟩ := L.cover {x.val} (vertex_good x)
    let c : L.cells := ⟨_,member⟩
    let i : I := ⟨c,⟨translateChoice g x.val,Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)⟩⟩
    refine ⟨i,⟨QuotientGroup.mk g⁻¹,Subgroup.mem_top _⟩,?_⟩
    change (QuotientGroup.mk g⁻¹ : G⧸K) • filledVertex disc K (g • x)=filledVertex disc K x
    rw [filled_orbit_group_moves_projected_vertex,inv_smul_smul]

theorem filled_walls_have_finite_orbit_bank (L : LocalFamily seeds) :
    HasOrbitBank (⊤ : Subgroup (G⧸K)) (Set.univ : Set W) := by
  have bank := equivariant_image_orbit_bank (filled_germs_have_finite_orbit_bank disc K L)
    (filledWallOfGerm disc K loops) (filled_wall_of_germ_moves disc K loops)
  rw [Set.image_univ] at bank
  have range : Set.range (filledWallOfGerm disc K loops)=Set.univ := by
    ext w
    constructor
    · exact fun _=>Set.mem_univ _
    · intro _
      obtain ⟨u,rfl⟩ := Quotient.mk_surjective w
      obtain ⟨e,read⟩ := u.property
      exact ⟨e,congrArg (unorientedFilledWall disc K loops) (Subtype.ext read)⟩
  rwa [range] at bank

def filledWallProximity (r : ℕ) : SimpleGraph W where
  Adj u v := u≠v ∧ ∃ x∈Support u,∃ y∈Support v,(D).d x y≤r
  symm := ⟨fun _ _ ⟨ne,x,hx,y,hy,near⟩=>⟨ne.symm,y,hy,x,hx,((D).symm y x).trans_le near⟩⟩
  loopless := ⟨fun _ ⟨ne,_⟩=>ne rfl⟩

theorem filled_wall_proximity_moves (r : ℕ) (g : G⧸K) {u v : W} (near : (filledWallProximity disc K loops r).Adj u v) :
    (filledWallProximity disc K loops r).Adj (g • u) (g • v) := by
  obtain ⟨different,x,hx,y,hy,close⟩ := near
  refine ⟨fun eq=>different ((MulAction.injective g) eq),g • x,?_,g • y,?_,?_⟩
  · rw [filled_wall_support_moves]
    exact Set.smul_mem_smul_set hx
  · rw [filled_wall_support_moves]
    exact Set.smul_mem_smul_set hy
  · rwa [filled_metric_action_isometric disc K loops]

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (L : LocalFamily seeds)
variable (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))

include geometry embed L images in
theorem filled_walls_through_vertex_finite (x : V) : {w : W | x∈Support w}.Finite := by
  let T := {e : FilledOrbitGerm disc K // filledGermSource disc K e=x}
  let neighbors := {y : V // (D).d x y≤1}
  let _ : Finite neighbors := (filled_metric_ball_finite disc K loops L images x 1).to_subtype
  let targets (e : T) : neighbors := ⟨filledGermTarget disc K e.val,by
    have eAdj := filled_germ_is_adjacent disc K e.val
    have bound : (H).dist (filledGermSource disc K e.val) (filledGermTarget disc K e.val)=1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr eAdj
    rw [e.property] at bound
    exact bound.le⟩
  have injective : Function.Injective targets := by
    intro a b eq
    have agree := congrArg (fun z : neighbors=>z.val) eq
    exact Subtype.ext (filled_germs_same_endpoints disc K geometry embed loops
      (a.property.trans b.property.symm) agree)
  let _ : Finite T := Finite.of_injective targets injective
  refine (Set.finite_range (fun a : T=>filledWallOfGerm disc K loops a.val)).subset ?_
  intro z hz
  obtain ⟨e,src,read⟩ := (filled_wall_support_has_crossing_germ disc K loops z x).mp hz
  exact ⟨⟨e,src⟩,read⟩

include geometry embed L images in
theorem filled_wall_proximity_has_finite_edge_orbits (r : ℕ) :
    ∃ F : Finset (W×W),∀ u v,(filledWallProximity disc K loops r).Adj u v →
      ∃ g : G⧸K,(g • u,g • v)∈F := by
  obtain ⟨I,finite,sites,cover⟩ := filled_vertices_have_finite_orbit_bank disc K L
  let _ : Finite I := finite
  let moves (x : V) := {w : W | x∈Support w}
  let pool (i : I) : Set (W×W) :=
    ⋃ y : {z : V | (D).d (sites i) z≤r},moves (sites i)×ˢmoves y.val
  have fin (i : I) : (pool i).Finite := by
    let _ : Finite {z : V | (D).d (sites i) z≤r} :=
      (filled_metric_ball_finite disc K loops L images (sites i) r).to_subtype
    exact Set.finite_iUnion (fun y=>(filled_walls_through_vertex_finite disc K loops geometry embed L images _).prod
      (filled_walls_through_vertex_finite disc K loops geometry embed L images y.val))
  let F := (Set.finite_iUnion fin).toFinset
  refine ⟨F,?_⟩
  rintro u v ⟨_,x,hx,y,hy,close⟩
  have xBank : x∈orbitBank (⊤ : Subgroup (G⧸K)) sites := cover.symm ▸ Set.mem_univ _
  obtain ⟨i,g,rfl⟩ := xBank
  let h := g.val⁻¹
  have closeY : (D).d (sites i) (h • y)≤r := by
    have eq := filled_metric_action_isometric disc K loops h (g.val • sites i) y
    change (D).d (g.val⁻¹ • (g.val • sites i)) (h • y)=_ at eq
    rw [inv_smul_smul] at eq
    exact eq.trans_le close
  refine ⟨h,?_⟩
  apply (Set.Finite.mem_toFinset (Set.finite_iUnion fin)).mpr
  apply Set.mem_iUnion.mpr
  refine ⟨i,Set.mem_iUnion.mpr ⟨⟨h • y,closeY⟩,?_,?_⟩⟩
  · change sites i∈Support (h • u)
    rw [filled_wall_support_moves]
    exact ⟨g.val • sites i,hx,inv_smul_smul g.val (sites i)⟩
  · change h • y∈Support (h • v)
    rw [filled_wall_support_moves]
    exact Set.smul_mem_smul_set hy

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_proximity_has_finite_edge_orbits
