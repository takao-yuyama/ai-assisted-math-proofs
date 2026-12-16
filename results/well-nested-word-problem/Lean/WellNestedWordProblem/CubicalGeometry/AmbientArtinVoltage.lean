import WellNestedWordProblem.CubicalGeometry.AmbientArtinAction

/-! The refined voltage classes on the principal component
are invariant under ambient translations because the actual
Artin development transforms affinely. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A R : Type} [GroupLaw A] [Group R] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeAmbientArtinVoltage : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

variable (N : Subgroup A) [N.Normal] [N.FiniteIndex] (disc : Discrete seeds)
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNCubeAmbientArtinVoltage : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N

local notation "Q" => (Orbit N (OrientedWalls seeds))
local notation "Op" => (oppositeWallOrbit N (seeds:=seeds))
local notation "Read" => (point N (V:=OrientedWalls seeds))
local notation "Cross" => (finiteCrossingLabels Read Op)

theorem ambient_artin_coordinates_at_vertex
    (P : SalvettiWallLabels seeds Cross) (labels : P.label=finiteWallLabel Read Op)
    (signs : P.sign=finiteWallSign Read Op) (different : ∀ q : Q,Op q≠q)
    (g : A) (x : Vertices seeds) :
    let _ := vertexAction disc
    let B := principalGrading seeds
    let o : Vertices seeds := ⟨principal seeds 1,.refl _⟩
    let dev := potential B (salvettiEdgeWeight P)
    let φ := ambientWallArtinEquiv N disc g
    dev (g • x)=(dev (g • o)*(φ (dev o))⁻¹)*φ (dev x) := by
  let _ := vertexAction disc
  dsimp only
  let B := principalGrading seeds
  let o : Vertices seeds := ⟨principal seeds 1,.refl _⟩
  have root (x : Vertices seeds) (zero : B.level x=0) : x=o :=
    Subtype.ext (x.property.dist_eq_zero_iff.mp zero).symm
  exact affine_coordinates_of_weight_transport B o root (potential B (salvettiEdgeWeight P))
    (salvettiEdgeWeight P) (fun {_ _} e=>(integrate B _ (salvetti_edge_weights_closed P) e).symm)
    (g • ·) (fun {_ _} e=>translate_edge g e) (ambientWallArtinEquiv N disc g).toMonoidHom
    (fun {_ _} e=>ambient_wall_action_on_salvetti_weights N disc P labels signs different g e) x

def ambientArtinVoltage (different : ∀ q : Q,Op q≠q) (ρ : Artin Cross→*R) :
    Artin Cross→*((A⧸N)→R) :=
  invariantVoltage (finiteAmbientArtinAction N different disc) ρ

theorem ambient_artin_voltage_refinement (different : ∀ q : Q,Op q≠q) (ρ : Artin Cross→*R) :
    (ambientArtinVoltage N disc different ρ).ker≤ρ.ker :=
  invariant_voltage_refines_quotient (finiteAmbientArtinAction N different disc) ρ

theorem ambient_translation_preserves_artin_voltage_classes
    (P : SalvettiWallLabels seeds Cross) (labels : P.label=finiteWallLabel Read Op)
    (signs : P.sign=finiteWallSign Read Op) (different : ∀ q : Q,Op q≠q) (ρ : Artin Cross→*R)
    (g : A) (x y : Vertices seeds) :
    let _ := vertexAction disc
    let dev := potential (principalGrading seeds) (salvettiEdgeWeight P)
    let v := ambientArtinVoltage N disc different ρ
    v (dev (g • x))=v (dev (g • y)) ↔ v (dev x)=v (dev y) := by
  let _ := vertexAction disc
  dsimp only
  let dev := potential (principalGrading seeds) (salvettiEdgeWeight P)
  let o : Vertices seeds := ⟨principal seeds 1,.refl _⟩
  let φ := ambientWallArtinEquiv N disc g
  let a := dev (g • o)*(φ (dev o))⁻¹
  let v := ambientArtinVoltage N disc different ρ
  have moves (z : Vertices seeds) : dev (g • z)=a*φ (dev z) :=
    ambient_artin_coordinates_at_vertex N disc P labels signs different g z
  have reads (z : Artin Cross) (k : A⧸N) : v (φ z) k=v z (k*QuotientGroup.mk g) :=
    invariant_voltage_reading (finiteAmbientArtinAction N different disc) ρ (QuotientGroup.mk g) k z
  change v (dev (g • x))=v (dev (g • y)) ↔ v (dev x)=v (dev y)
  rw [moves x,moves y,map_mul v a (φ (dev x)),map_mul v a (φ (dev y)),mul_left_cancel_iff]
  constructor
  · intro h
    ext k
    have value := congrFun h (k*(QuotientGroup.mk g)⁻¹)
    simpa only [reads,inv_mul_cancel_right] using value
  · intro h
    ext k
    rw [reads,reads,h]

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ambient_translation_preserves_artin_voltage_classes
