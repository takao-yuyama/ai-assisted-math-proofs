import WellNestedWordProblem.CubicalGeometry.FilledWallActions

/-! Forgetting orientation pairs the two opposite halfspaces.
The supporting vertices of the resulting wall are the union
of the two banks, and the ambient action respects this union. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "OW" => (FilledOrientedWall disc K loops)
local notation "WallOf" => (orientedWallOfFilledGerm disc K loops)
local notation "Bank" => (filledOrientedWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Rev" => (reverseFilledGerm disc K)

local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledUnorientedWalls : MulAction (G⧸K) V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledUnorientedWalls : MulAction (G⧸K) (FilledOrbitGerm disc K) := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledUnorientedWalls : MulAction (G⧸K) OW := filledOrientedWallAction disc K loops

def filledWallComplement (w : OW) : OW :=
  ⟨w.valᶜ,by
    obtain ⟨e,eq⟩ := w.property
    exact ⟨Rev e,(filled_reverse_directed_side disc K loops e).trans (congrArg Compl.compl eq)⟩⟩

local notation "Other" => (filledWallComplement disc K loops)

omit [K.Normal] in
@[simp] theorem filled_wall_complement_twice (w : OW) : Other (Other w)=w :=
  Subtype.ext (compl_compl _)

omit [K.Normal] in
theorem filled_wall_complement_of_germ (e : FilledOrbitGerm disc K) : Other (WallOf e)=WallOf (Rev e) :=
  Subtype.ext (filled_reverse_directed_side disc K loops e).symm

theorem filled_wall_complement_moves (g : G⧸K) (w : OW) : Other (g • w)=g • Other w := by
  apply Subtype.ext
  change (g • w.val)ᶜ=g • w.valᶜ
  ext x
  change (x∉g • w.val) ↔ x∈g • w.valᶜ
  constructor
  · intro no
    exact ⟨g⁻¹ • x,fun yes=>no ⟨g⁻¹ • x,yes,smul_inv_smul g x⟩,smul_inv_smul g x⟩
  · rintro ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
    exact hx ((MulAction.injective g same) ▸ hy)

def filledWallSetoid : Setoid OW where
  r u v := u=v ∨ u=Other v
  iseqv := {
    refl := fun _=>.inl rfl
    symm := by
      intro x y h
      change x=y ∨ x=Other y at h
      rcases h with rfl|rfl
      · exact .inl rfl
      · exact .inr (filled_wall_complement_twice disc K loops _).symm
    trans := by
      intro x y z h k
      change x=y ∨ x=Other y at h
      change y=z ∨ y=Other z at k
      rcases h with rfl|rfl
      · exact k
      · rcases k with rfl|rfl
        · exact .inr rfl
        · exact .inl (filled_wall_complement_twice disc K loops _) }

abbrev FilledWall := Quotient (filledWallSetoid disc K loops)

local notation "W" => (FilledWall disc K loops)

def unorientedFilledWall (w : OW) : W := Quotient.mk (filledWallSetoid disc K loops) w

def filledWallOfGerm (e : FilledOrbitGerm disc K) : W := unorientedFilledWall disc K loops (WallOf e)

@[instance_reducible] def filledWallAction : MulAction (G⧸K) W where
  smul g := Quotient.map (g • ·) (by
    intro w v h
    change w=v ∨ w=Other v at h
    change g • w=g • v ∨ g • w=Other (g • v)
    rcases h with rfl|eq
    · exact .inl rfl
    · exact .inr ((congrArg (g • ·) eq).trans (filled_wall_complement_moves disc K loops g v).symm))
  one_smul q := by
    obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
    exact congrArg (unorientedFilledWall disc K loops) (one_smul _ _)
  mul_smul g h q := by
    obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
    exact congrArg (unorientedFilledWall disc K loops) (mul_smul _ _ _)

local instance instMulActionQuotientSubgroupFilledWall : MulAction (G⧸K) W := filledWallAction disc K loops

theorem filled_wall_of_germ_moves (g : G⧸K) (e : FilledOrbitGerm disc K) :
    filledWallOfGerm disc K loops (g • e)=g • filledWallOfGerm disc K loops e :=
  congrArg (unorientedFilledWall disc K loops) (oriented_wall_of_filled_germ_moves disc K loops g e)

theorem filled_wall_bank_moves (g : G⧸K) (w : OW) : Bank (g • w)=g • Bank w := by
  ext x
  constructor
  · rintro ⟨e,here,rfl⟩
    have prep : WallOf (g⁻¹ • e)=w := by
      rw [oriented_wall_of_filled_germ_moves,show WallOf e=g • w from here,inv_smul_smul]
    refine ⟨Src (g⁻¹ • e),⟨g⁻¹ • e,prep,rfl⟩,?_⟩
    rw [filled_germ_source_moves]
    exact smul_inv_smul g (Src e)
  · rintro ⟨_,⟨e,here,rfl⟩,rfl⟩
    exact ⟨g • e,(oriented_wall_of_filled_germ_moves disc K loops g e).trans (congrArg (g • ·) here),
      filled_germ_source_moves disc K g e⟩

def filledWallSupport : W→Set V :=
  Quotient.lift (fun w : OW=>Bank w∪Bank (Other w)) (by
    intro x y h
    change x=y ∨ x=Other y at h
    rcases h with rfl|rfl
    · rfl
    · rw [filled_wall_complement_twice,Set.union_comm])

theorem filled_wall_support_moves (g : G⧸K) (w : W) :
    filledWallSupport disc K loops (g • w)=g • filledWallSupport disc K loops w := by
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective w
  change Bank (g • v)∪Bank (Other (g • v))=g • (Bank v∪Bank (Other v))
  rw [filled_wall_complement_moves,filled_wall_bank_moves,filled_wall_bank_moves,Set.smul_set_union]

omit [K.Normal] in
theorem filled_wall_support_has_crossing_germ (w : W) (x : V) :
    x∈filledWallSupport disc K loops w ↔
      ∃ e : FilledOrbitGerm disc K,Src e=x ∧ filledWallOfGerm disc K loops e=w := by
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective w
  constructor
  · change x∈Bank v∪Bank (Other v) → _
    rintro (⟨e,read,src⟩|⟨e,read,src⟩)
    · exact ⟨e,src,congrArg (unorientedFilledWall disc K loops) read⟩
    · exact ⟨e,src,Quotient.sound (Or.inr read)⟩
  · rintro ⟨e,src,read⟩
    have relation : WallOf e=v ∨ WallOf e=Other v := Quotient.exact read
    exact relation.elim (fun h=>.inl ⟨e,h,src⟩) (fun h=>.inr ⟨e,h,src⟩)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_support_has_crossing_germ
