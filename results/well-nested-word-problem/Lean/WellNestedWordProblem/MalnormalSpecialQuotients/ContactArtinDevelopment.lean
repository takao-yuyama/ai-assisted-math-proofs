import WellNestedWordProblem.CubicalGeometry.CrossingContactCovers
import WellNestedWordProblem.CubicalGeometry.AmbientArtinVoltage
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedChamberHalfspaces

/-! Retain the actual Artin development of a normal contact cover
and its affine action by all ambient translations. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTContactArtinDevelopment : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

variable (N : Subgroup A) [N.Normal] [N.FiniteIndex] (disc : Discrete seeds)
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTContactArtinDevelopment : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N

local notation "Q" => Orbit N (OrientedWalls seeds)
local notation "Op" => oppositeWallOrbit N (seeds:=seeds)
local notation "Read" => point N (V:=OrientedWalls seeds)
local notation "Cross" => finiteCrossingLabels Read Op
local notation "Label" => WallOrbitAlphabet (seeds:=seeds) N
private def contactBase : Vertices seeds := ⟨principal seeds 1,.refl _⟩

local notation "root" => (contactBase (seeds:=seeds))

structure ContactArtinChart where
  V : Type
  finite : Finite V
  model : Local Cross V
  origin : V
  chart : Vertices seeds≃sites model origin
  quotientVertices : letI := vertexAction disc; V≃Orbit N (Vertices seeds)
  projects : letI := vertexAction disc; letI := finite; ∀ x,quotientVertices (proj model origin (chart x))=point N x
  ir : ∀ a,¬Cross a a
  noSwap : ∀ q : Q,Op q≠q
  origin_coord : (chart root).val=1
  labeled : ∃ P : SalvettiWallLabels seeds Cross,
    P.label=finiteWallLabel Read Op ∧
    ∀ a x y,signedLocalEdge P a true x y ↔ (chart y).val=(chart x).val*gen Cross a
  affine : letI := vertexAction disc; ∀ (g : A) (x : Vertices seeds),
    (chart (g • x)).val=(chart (g • root)).val*ambientWallArtinEquiv N disc g (chart x).val

set_option maxHeartbeats 1200000 in
theorem contact_cover_has_actual_artin_chart (family : LocalFamily seeds)
    (cover : WallContactCover disc N) : Nonempty (ContactArtinChart N disc) := by
  let _ := vertexAction disc
  let _ : Finite (Orbit A (Vertices seeds)) := finite_cubical_vertex_orbits disc family
  have distinct {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val) (ne : y≠z) :=
    cover.distinct ⟨x,y,z,xy,xz⟩ ne
  have noMix {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val) (_ : y≠z)
      {a b c : Vertices seeds} (ab : (dualGraph seeds).Adj a.val b.val)
      (ac : (dualGraph seeds).Adj a.val c.val) (bits : Bool×Bool) :=
    cover.crossing ⟨a,b,c,ab,ac⟩ ⟨x,y,z,xy,xz⟩ bits
  obtain ⟨P,labels,signs,ir,keeps⟩ := salvetti_labels_of_wall_contact_cover N disc cover.cooriented @distinct @noMix
  have diff (q : Q) : Op q≠q := by
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective q
    intro flip
    have eq : point N (oppositeWall u)=point N u := flip
    obtain ⟨k,bad⟩ : ∃ k : N,k • u=oppositeWall u := Quotient.exact eq
    exact cover.cooriented u k bad
  let X := localOfWallLabels P ir
  let moves (k : N) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
      (dualGraph seeds).Adj (k • x).val (k • y).val := translate_edge k.val e
  let stable := local_wall_labels_equivariant P ir @moves keeps
  let Y := quotientLocal X stable
  let B := principalGrading seeds
  let weight := salvettiEdgeWeight P
  let dev := potential B weight
  have base : dev root=1 := by
    change potential B weight root=1
    rw [potential,dite_eq_left (show B.level root=0 from SimpleGraph.dist_self)]
  have isRoot (z : Vertices seeds) (zero : B.level z=0) : z=root :=
    Subtype.ext (z.property.dist_eq_zero_iff.mp zero).symm
  have step (l : Label) {x y : Vertices seeds} (e : X.edge l x y) : dev y=dev x*gen Cross l := by
    obtain ⟨xy,atL,dir⟩ := e
    have h := integrate B weight (salvetti_edge_weights_closed P) xy
    rw [show weight x y=letter Cross (P.label (discardedHalfspace xy),P.sign (discardedHalfspace xy))
      from salvetti_edge_weight_of_adj P xy,atL,dir] at h
    exact h.symm
  have covers {x y : Vertices seeds} (e : B.edge x y) : ∃ a,X.edge a x y ∨ X.edge a y x := by
    by_cases h : P.sign (discardedHalfspace e)=true
    · exact ⟨_,.inl ⟨e,rfl,h⟩⟩
    · exact ⟨_,.inr (reverse_signedLocalEdge P ⟨e,rfl,Bool.eq_false_iff.mpr h⟩)⟩
  obtain ⟨chart,coords,projects,edges⟩ := development_of_integrated_labels X stable root dev base @step
    (MalnormalSpecialQuotients.Canonical.labeled_paths_of_graded_adjacency X B root isRoot @covers)
  refine ⟨⟨Orbit N (Vertices seeds),inferInstance,Y,point N root,chart,Equiv.refl _,projects,ir,diff,
    (coords root).trans base,⟨P,labels,edges⟩,?_⟩⟩
  intro g x
  rw [coords,coords,coords]
  have h := ambient_artin_coordinates_at_vertex N disc P labels signs diff g x
  change dev (g • x)=(dev (g • root)*(ambientWallArtinEquiv N disc g (dev root))⁻¹)*
    ambientWallArtinEquiv N disc g (dev x) at h
  simpa only [base,map_one,inv_one,mul_one] using h

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.contact_cover_has_actual_artin_chart
