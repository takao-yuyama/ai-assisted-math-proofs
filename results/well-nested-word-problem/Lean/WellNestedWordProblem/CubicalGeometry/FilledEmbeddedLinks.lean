import WellNestedWordProblem.CubicalGeometry.DualCellConnectivity
import WellNestedWordProblem.CubicalGeometry.FilledOrbitBipartite
import WellNestedWordProblem.CubicalGeometry.HeightOneEmbeddedCells
import WellNestedWordProblem.CubicalGeometry.LinkFlag

/-! Actual cubes in a flag filling lift a clique of orbit germs.
The entire cube is in the principal component, and the filling
projection is injective on all its vertices. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

theorem dual_cube_good_of_reachable_corner {c : Finset (Orientation seeds)}
    (cube : IsDualCube c) {x : Vertices seeds} (corner : x.val∈c) : Good c := by
  refine ⟨cube,?_⟩
  intro y hy
  let P (v : Orientation seeds) := (dualGraph seeds).Reachable (principal seeds 1) v
  have step (a : Orientation seeds) (_ : a∈c) (b : Orientation seeds) (_ : b∈c)
      (ab : (dualGraph seeds).Adj a b) : P a=P b :=
    propext ⟨fun ha=>ha.trans ab.reachable,fun hb=>hb.trans ab.symm.reachable⟩
  change P y
  rw [←eq_on_dual_cell cube P step corner hy]
  exact x.property

def filledCubeVertex (disc : Discrete seeds) (K : Subgroup G) {c : Finset (Orientation seeds)}
    (good : Good c) (x : c) : FilledOrbitVertex disc K :=
  filledVertex disc K ⟨x.val,good.2 _ x.property⟩

theorem filled_cube_vertex_injective (disc : Discrete seeds) (K : Subgroup G) (embed : CellsEmbedded seeds K)
    {c : Finset (Orientation seeds)} (good : Good c) : Function.Injective (filledCubeVertex disc K good) := by
  let _ := vertexAction disc
  intro x y eq
  let xx : Vertices seeds := ⟨x.val,good.2 _ x.property⟩
  let yy : Vertices seeds := ⟨y.val,good.2 _ y.property⟩
  change (⟦xx⟧ : FilledOrbitVertex disc K)=⟦yy⟧ at eq
  obtain ⟨k,h⟩ := Quotient.exact eq
  have moves : translateChoice k.val y.val=x.val := congrArg Subtype.val (show k.val • yy=xx from h)
  exact Subtype.ext (embed c good y.val y.property x.val x.property k.val k.property moves).symm

def filledCubeVertexEmbedding (disc : Discrete seeds) (K : Subgroup G) (embed : CellsEmbedded seeds K)
    {c : Finset (Orientation seeds)} (good : Good c) : c ↪ FilledOrbitVertex disc K :=
  ⟨filledCubeVertex disc K good,filled_cube_vertex_injective disc K embed good⟩

theorem filled_cube_vertex_embedding_adj (disc : Discrete seeds) (K : Subgroup G) (embed : CellsEmbedded seeds K)
    {c : Finset (Orientation seeds)} (good : Good c) {x y : c} (adj : (dualGraph seeds).Adj x.val y.val) :
    FilledOrbitAdj disc K (filledCubeVertexEmbedding disc K embed good x) (filledCubeVertexEmbedding disc K embed good y) :=
  ⟨⟨x.val,good.2 _ x.property⟩,⟨y.val,good.2 _ y.property⟩,adj,rfl,rfl⟩

/-- The embedding keeps the base and all the prescribed germs. In
particular, no two corners of the lifted cube are identified. -/
theorem filled_flag_clique_has_embedded_cube (disc : Discrete seeds) (K : Subgroup G)
    (flag : OrbitLinkFlag seeds disc K) (embed : CellsEmbedded seeds K) :
    let _ := germAction disc
    ∀ (A : Finset (Orbit K (Germ seeds))) (e : Germ seeds), ⟦e⟧∈A →
      (∀u∈A,∀v∈A,u≠v → Edge K (germGraph seeds) u v) →
      ∃ (c : Finset (Orientation seeds)) (good : Good c) (base : e.base.val∈c),
        filledCubeVertexEmbedding disc K embed good ⟨e.base.val,base⟩=filledVertex disc K e.base ∧
        (∀u∈A,∃ (z : Germ seeds) (tip : z.tip.val∈c),
          (⟦z⟧ : Orbit K (Germ seeds))=u ∧ z.base=e.base ∧
          filledCubeVertexEmbedding disc K embed good ⟨z.tip.val,tip⟩=filledVertex disc K z.tip) ∧
        ∀z : Germ seeds,z.base=e.base → z.tip.val∈c → (⟦z⟧ : Orbit K (Germ seeds))∈A := by
  let _ := germAction disc
  dsimp only
  intro A e mem pairwise
  obtain ⟨c,cube,base,contains,only_⟩ := flag A e mem pairwise
  let good := dual_cube_good_of_reachable_corner cube base
  refine ⟨c,good,base,rfl,?_,only_⟩
  intro u hu
  obtain ⟨z,here,src,tip⟩ := contains u hu
  exact ⟨z,tip,here,src,rfl⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_flag_clique_has_embedded_cube
