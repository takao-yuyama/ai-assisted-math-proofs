import WellNestedWordProblem.CubicalGeometry.FilledWallBanks
import WellNestedWordProblem.CubicalGeometry.FilledOrbitAction
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! The ambient action on the filled graph preserves oriented
walls and their banks. Cocompactness on original germs gives
cocompactness on each filled bank for its wall stabilizer. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open scoped Pointwise Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

@[instance_reducible] def filledGermGroupAction : MulAction (G⧸K) (FilledOrbitGerm disc K) :=
  let _ := germAction disc
  normalOrbitQuotientAction K

local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledWallActions : MulAction (G⧸K) (FilledOrbitGerm disc K) := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledWallActions : MulAction (G⧸K) (FilledOrbitVertex disc K) := filledOrbitGroupAction disc K

theorem filled_germ_group_moves_representative (g : G) (e : Germ seeds) :
    let _ := germAction disc
    (QuotientGroup.mk g : G⧸K) • filledGerm disc K e=filledGerm disc K (g • e) := rfl

theorem filled_germ_source_moves (g : G⧸K) (e : FilledOrbitGerm disc K) :
    filledGermSource disc K (g • e)=g • filledGermSource disc K e := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨e,rfl⟩ := Quotient.mk_surjective e
  have moved := filled_germ_group_moves_representative disc K g e
  change filledGermSource disc K ((QuotientGroup.mk g : G⧸K) • filledGerm disc K e)=
    (QuotientGroup.mk g : G⧸K) • filledGermSource disc K (filledGerm disc K e)
  rw [moved]
  rfl

theorem filled_germ_target_moves (g : G⧸K) (e : FilledOrbitGerm disc K) :
    filledGermTarget disc K (g • e)=g • filledGermTarget disc K e := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨e,rfl⟩ := Quotient.mk_surjective e
  have moved := filled_germ_group_moves_representative disc K g e
  change filledGermTarget disc K ((QuotientGroup.mk g : G⧸K) • filledGerm disc K e)=
    (QuotientGroup.mk g : G⧸K) • filledGermTarget disc K (filledGerm disc K e)
  rw [moved]
  rfl

local notation "Side" => (filledDirectedSide disc K loops)

theorem filled_directed_side_moves (g : G⧸K) (e : FilledOrbitGerm disc K) :
    Side (g • e)=g • Side e := by
  ext x
  constructor
  · intro yes
    refine ⟨g⁻¹ • x,?_,smul_inv_smul g x⟩
    change (filledOrbitGraph disc K loops).dist (g⁻¹ • x) (filledGermSource disc K e)<
      (filledOrbitGraph disc K loops).dist (g⁻¹ • x) (filledGermTarget disc K e)
    have reads := yes
    change (filledOrbitGraph disc K loops).dist x (filledGermSource disc K (g • e))<
      (filledOrbitGraph disc K loops).dist x (filledGermTarget disc K (g • e)) at reads
    rw [filled_germ_source_moves,filled_germ_target_moves] at reads
    have left := filled_orbit_action_isometric disc K loops g (g⁻¹ • x) (filledGermSource disc K e)
    have right := filled_orbit_action_isometric disc K loops g (g⁻¹ • x) (filledGermTarget disc K e)
    rw [smul_inv_smul] at left right
    rwa [←left,←right]
  · rintro ⟨y,yes,rfl⟩
    change (filledOrbitGraph disc K loops).dist (g • y) (filledGermSource disc K (g • e))<
      (filledOrbitGraph disc K loops).dist (g • y) (filledGermTarget disc K (g • e))
    rw [filled_germ_source_moves,filled_germ_target_moves,filled_orbit_action_isometric disc K loops,
      filled_orbit_action_isometric disc K loops]
    exact yes

abbrev FilledOrientedWall := Set.range Side

def orientedWallOfFilledGerm (e : FilledOrbitGerm disc K) : FilledOrientedWall disc K loops :=
  ⟨Side e,⟨e,rfl⟩⟩

@[instance_reducible] def filledOrientedWallAction : MulAction (G⧸K) (FilledOrientedWall disc K loops) where
  smul g w := ⟨g • w.val,by
    obtain ⟨e,eq⟩ := w.property
    exact ⟨g • e,(filled_directed_side_moves disc K loops g e).trans (congrArg (g • ·) eq)⟩⟩
  one_smul w := Subtype.ext (one_smul _ _)
  mul_smul g h w := Subtype.ext (mul_smul _ _ _)

local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall : MulAction (G⧸K) (FilledOrientedWall disc K loops) := filledOrientedWallAction disc K loops

theorem oriented_wall_of_filled_germ_moves (g : G⧸K) (e : FilledOrbitGerm disc K) :
    orientedWallOfFilledGerm disc K loops (g • e)=g • orientedWallOfFilledGerm disc K loops e :=
  Subtype.ext (filled_directed_side_moves disc K loops g e)

def filledOrientedWallBank (w : FilledOrientedWall disc K loops) : Set (FilledOrbitVertex disc K) :=
  filledGermSource disc K '' {e | orientedWallOfFilledGerm disc K loops e=w}

omit [K.Normal] in
theorem filled_oriented_bank_of_germ (e : FilledOrbitGerm disc K) :
    filledOrientedWallBank disc K loops (orientedWallOfFilledGerm disc K loops e)=filledWallBank disc K loops e := by
  ext x
  constructor
  · rintro ⟨f,h,rfl⟩
    exact ⟨f,rfl,congrArg Subtype.val h⟩
  · rintro ⟨f,rfl,h⟩
    exact ⟨f,Subtype.ext h,rfl⟩

theorem filled_germs_have_finite_orbit_bank (L : LocalFamily seeds) :
    HasOrbitBank (⊤ : Subgroup (G⧸K)) (Set.univ : Set (FilledOrbitGerm disc K)) := by
  let _ := germAction disc
  obtain ⟨R,hit,_⟩ := germ_orbits disc L
  refine ⟨R,inferInstance,fun e=>filledGerm disc K e.val,?_⟩
  ext e
  constructor
  · exact fun _=>Set.mem_univ _
  · intro _
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
    obtain ⟨g,mem⟩ := hit a
    refine ⟨⟨g • a,mem⟩,⟨QuotientGroup.mk g⁻¹,Subgroup.mem_top _⟩,?_⟩
    change (QuotientGroup.mk g⁻¹ : G⧸K) • filledGerm disc K (g • a)=filledGerm disc K a
    rw [filled_germ_group_moves_representative,inv_smul_smul]

theorem filled_oriented_wall_bank_cocompact (L : LocalFamily seeds) (w : FilledOrientedWall disc K loops) :
    HasOrbitBank (MulAction.stabilizer (G⧸K) w) (filledOrientedWallBank disc K loops w) := by
  have fibre := MalnormalSpecialQuotients.equivariant_fiber_orbit_bank (filled_germs_have_finite_orbit_bank disc K L)
    (orientedWallOfFilledGerm disc K loops) (oriented_wall_of_filled_germ_moves disc K loops) w
  exact equivariant_image_orbit_bank fibre (filledGermSource disc K) (filled_germ_source_moves disc K)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_oriented_wall_bank_cocompact
