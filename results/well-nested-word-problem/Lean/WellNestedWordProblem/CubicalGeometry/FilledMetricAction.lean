import WellNestedWordProblem.CubicalGeometry.FilledOrbitAction
import WellNestedWordProblem.CubicalGeometry.ProjectedVertexGraph
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WNGeometryHexagonIntegral

/-! The actual filled orbit graph has a proper cocompact
ordered-edge action and admits graph geodesics. All finiteness
claims come from the original representatives and finite
images of cell stabilizers. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)

def filledMetric : Distance V where
  d := (H).dist
  refl _ := SimpleGraph.dist_self
  symm _ _ := SimpleGraph.dist_comm
  triangle _ _ _ := (filled_orbit_graph_connected disc K loops).dist_triangle

theorem filled_metric_geodesic : Geodesic (filledMetric disc K loops) := by
  intro x y
  have conn := filled_orbit_graph_connected disc K loops
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
  let s : Arc (filledMetric disc K loops) := {
    n := p.length
    v := p.getVert
    iso := by
      intro i j ij jn
      have low := SimpleGraph.dist_le (p.take i)
      have high := SimpleGraph.dist_le (p.drop j)
      have mid := SimpleGraph.dist_le ((p.drop i).take (j-i))
      rw [p.take_length] at low
      rw [p.drop_length] at high
      rw [SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_getVert,Nat.add_sub_of_le ij] at mid
      have a := conn.dist_triangle (u:=x) (v:=p.getVert i) (w:=p.getVert j)
      have b := conn.dist_triangle (u:=x) (v:=p.getVert j) (w:=y)
      change (H).dist (p.getVert i) (p.getVert j)=j-i
      omega }
  exact ⟨s,p.getVert_zero,p.getVert_length,hp⟩

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledMetricAction : MulAction (G⧸K) V := filledOrbitGroupAction disc K

theorem filled_metric_action_isometric (g : G⧸K) (x y : V) :
    (filledMetric disc K loops).d (g • x) (g • y)=(filledMetric disc K loops).d x y :=
  filled_orbit_action_isometric disc K loops g x y

theorem filled_vertex_stabilizer_image (x : Vertices seeds) :
    let _ := vertexAction disc
    MulAction.stabilizer (G⧸K) (filledVertex disc K x)=
      (MulAction.stabilizer G x).map (QuotientGroup.mk' K) := by
  let _ := vertexAction disc
  dsimp only
  ext q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.mem_stabilizer_iff,filled_orbit_group_moves_projected_vertex]
  constructor
  · intro eq
    obtain ⟨k,move⟩ := Quotient.exact eq
    change k.val • x=g • x at move
    refine ⟨k.val⁻¹*g,?_,?_⟩
    · change (k.val⁻¹*g) • x=x
      rw [mul_smul,←move,inv_smul_smul]
    · have mem : k.val∈(QuotientGroup.mk' K).ker := by rw [QuotientGroup.ker_mk'];exact k.property
      simp only [map_mul,map_inv,MonoidHom.mem_ker.mp mem,inv_one,one_mul]
      rfl
  · rintro ⟨h,fix,same⟩
    have follows := filled_orbit_group_moves_projected_vertex disc K h x
    change (QuotientGroup.mk h : G⧸K)=(QuotientGroup.mk g : G⧸K) at same
    rw [same,filled_orbit_group_moves_projected_vertex] at follows
    change h • x=x at fix
    rwa [fix] at follows

theorem filled_vertex_stabilizers_are_finite
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (v : V) : Finite (MulAction.stabilizer (G⧸K) v) := by
  let _ := vertexAction disc
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
  have match_ : MulAction.stabilizer G x=stabilizer {x.val} := by
    ext g
    rw [preserves_iff,MulAction.mem_stabilizer_iff,Finset.image_singleton,Finset.singleton_inj]
    exact Subtype.ext_iff
  change Finite (MulAction.stabilizer (G⧸K) (filledVertex disc K x))
  rw [filled_vertex_stabilizer_image,match_]
  exact images _ (vertex_good x)

theorem filled_metric_ball_finite (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (x : V) (r : ℕ) : {y | (filledMetric disc K loops).d x y≤r}.Finite := by
  let _ := vertexAction disc
  let _ := germAction disc
  obtain ⟨R,hits,_⟩ := germ_orbits disc L
  let code (a : Germ seeds) := (filledVertex disc K a.base,filledVertex disc K a.tip)
  let F := R.image code
  have full (u v : V) (edge : (H).Adj u v) : ∃ g : G⧸K,(g • u,g • v)∈F := by
    obtain ⟨a,b,e,rfl,rfl⟩ := edge
    let d : Germ seeds := ⟨a,b,e⟩
    obtain ⟨g,atR⟩ := hits d
    refine ⟨QuotientGroup.mk g,Finset.mem_image.mpr ⟨g • d,atR,?_⟩⟩
    exact Prod.ext (filled_orbit_group_moves_projected_vertex disc K g a).symm
      (filled_orbit_group_moves_projected_vertex disc K g b).symm
  have near (u : V) := WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_neighbors (H) F full u
    (filled_vertex_stabilizers_are_finite disc K images u)
  apply (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_ball (H) near x r).subset
  intro y distance
  obtain ⟨walk,len⟩ := ((filled_orbit_graph_connected disc K loops) x y).exists_walk_length_eq_dist
  exact ⟨walk,len.trans_le distance⟩

theorem filled_metric_action_proper (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (x : V) (r : ℕ) : {g : G⧸K | (filledMetric disc K loops).d x (g • x)≤r}.Finite := by
  let ball := {y | (filledMetric disc K loops).d x y≤r}
  let _ : Finite ball := (filled_metric_ball_finite disc K loops L images x r).to_subtype
  have fin : ∀ y : ball,{g : G⧸K | g • x=y.val}.Finite := fun y=>
    WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters x y.val (filled_vertex_stabilizers_are_finite disc K images x)
  exact (Set.finite_iUnion fin).subset (fun g inside=>Set.mem_iUnion.mpr ⟨⟨g • x,inside⟩,rfl⟩)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_metric_action_proper
