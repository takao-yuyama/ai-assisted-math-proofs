import WellNestedWordProblem.CubicalGeometry.RelativeBankActions
import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity

/-! The relative wall family on an orbit of a bank stabilizer
has discrete finite seeds and a proper wall metric. Every
translated side in the seeds still comes from a relative germ. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3200000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "D" => (filledMetric disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Orient" => (orientedWallOfFilledGerm disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "J" => (filledBankGroup disc K loops)
local notation "Rel" => (RelativeFilledWalls disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRelativeBankSeeds : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeRelativeBankSeeds : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeRelativeBankSeeds : MulAction Quo (FilledOrientedWall disc K loops) := filledOrientedWallAction disc K loops

def filledRelativeWallSide (f : E) (w : Rel (Bank f)) (x : Bank f) : Bool := by
  classical
  exact decide (x.val∈w.val.val)

omit [K.Normal] in
theorem filled_relative_wall_side_reads (f : E) (w : Rel (Bank f)) (x : Bank f) :
    filledRelativeWallSide disc K loops f w x=true ↔ x.val∈w.val.val := by
  classical
  simp [filledRelativeWallSide]

theorem filled_relative_wall_side_equivariant (f : E) :
    letI : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
    letI := filledBankVertexAction disc K loops f
    letI := relativeFilledWallAction disc K loops f
    ∀ (g : J f) w x,filledRelativeWallSide disc K loops f (g • w) (g • x)=filledRelativeWallSide disc K loops f w x := by
  let _ : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
  let _ := filledBankVertexAction disc K loops f
  let _ := relativeFilledWallAction disc K loops f
  intro g w x
  apply Bool.eq_iff_iff.mpr
  rw [filled_relative_wall_side_reads,filled_relative_wall_side_reads]
  change g.val • x.val∈g.val • w.val.val ↔ x.val∈w.val.val
  exact Set.smul_mem_smul_set_iff

omit [K.Normal] in
theorem filled_relative_wall_separators_eq (f : E) (x y : Bank f) :
    physicalSeparators (filledRelativeWallSide disc K loops f) x y =
      relativeFilledSeparators disc K loops (Bank f) x.val y.val := by
  ext w
  change filledRelativeWallSide disc K loops f w x ≠ filledRelativeWallSide disc K loops f w y ↔
    ¬(x.val∈w.val.val ↔ y.val∈w.val.val)
  rw [ne_eq,Bool.eq_iff_iff,filled_relative_wall_side_reads,filled_relative_wall_side_reads]

theorem filled_relative_seed_side_has_germ (f : E) (o : Bank f) (R : List (Rel (Bank f))) :
    letI : GroupLaw (J f) := WNPlane.projectLaw _
    letI : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
    letI := filledBankVertexAction disc K loops f
    letI := relativeFilledWallAction disc K loops f
    ∀ U∈orbits (R.map (pulledSide (G:=J f) (filledRelativeWallSide disc K loops f) o)),
      ∃ e : E,Src e∈Bank f ∧ Dst e∈Bank f ∧
        ∀ g : J f,g∈U ↔ g.val • o.val∈Side e := by
  let _ : GroupLaw (J f) := WNPlane.projectLaw _
  let _ : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
  let _ := filledBankVertexAction disc K loops f
  let _ := relativeFilledWallAction disc K loops f
  intro U h
  obtain ⟨a,atR,g,read⟩ := h
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp atR
  have equiv := pulled_side_equivariant (filledRelativeWallSide disc K loops f) o
    (filled_relative_wall_side_equivariant disc K loops f) g w
  obtain ⟨e,wall,start,finish⟩ := (g • w).property
  have edgeRead (b : J f) :
      b∈pulledSide (G:=J f) (filledRelativeWallSide disc K loops f) o (g • w) ↔ b.val • o.val∈Side e := by
    change filledRelativeWallSide disc K loops f (g • w) (b • o)=true ↔ _
    rw [filled_relative_wall_side_reads,←wall]
    rfl
  rcases read with direct|opposite
  · rw [equiv] at direct
    exact ⟨e,start,finish,fun b=>direct ▸ edgeRead b⟩
  · rw [equiv] at opposite
    refine ⟨Rev e,?_,?_,?_⟩
    · rwa [filled_germ_reverse_source]
    · rwa [filled_germ_reverse_target]
    · intro b
      rw [opposite,filled_reverse_directed_side]
      exact not_congr (edgeRead b)

variable (L : LocalFamily seeds)
variable (images : ∀ c : Finset (Orientation seeds),Good c→Finite ((stabilizer c).map (QuotientGroup.mk' K)))
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include L images geometry embed in
theorem filled_bank_has_proper_relative_seeds (f : E) (o : Bank f) :
    letI : GroupLaw (J f) := WNPlane.projectLaw _
    ∃ s : List (Set (J f)), Discrete s ∧
      (∀ r : ℕ,{g : J f | principalWallDistance s 1 g≤r}.Finite) ∧
      (∀ U∈orbits s,∃ e : E,Src e∈Bank f ∧ Dst e∈Bank f ∧
        ∀ g : J f,g∈U ↔ g.val • o.val∈Side e) := by
  classical
  let _ : GroupLaw (J f) := WNPlane.projectLaw _
  let _ : Monoid (J f) := (@Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)).toMonoid
  let _ := filledBankVertexAction disc K loops f
  let _ := relativeFilledWallAction disc K loops f
  let side := filledRelativeWallSide disc K loops f
  obtain ⟨R,tangent,covers⟩ := filled_bank_relative_germ_representatives disc K loops L images geometry embed f
  let wall (e : R) : Rel (Bank f) := ⟨Orient e.val,⟨e.val,rfl,(tangent _ e.property).1,(tangent _ e.property).2⟩⟩
  let reps := R.attach.toList.map wall
  have hit (w : Rel (Bank f)) : ∃ z∈reps,∃ g : J f,w=g • z := by
    obtain ⟨e,read,start,finish⟩ := w.property
    obtain ⟨g,r,inR,moved⟩ := covers e start finish
    refine ⟨wall ⟨r,inR⟩,List.mem_map.mpr ⟨⟨r,inR⟩,by simp,rfl⟩,g,Subtype.ext ?_⟩
    change w.val=g.val • Orient r
    rw [←read,moved,oriented_wall_of_filled_germ_moves]
  have convex : Convex D (Bank f) := fun _ hx _ hy _ h=>filled_wall_bank_convex disc K loops geometry embed f hx hy h
  have fin (x y : Bank f) : (physicalSeparators side x y).Finite := by
    rw [filled_relative_wall_separators_eq disc K loops f x y]
    exact relative_filled_separators_finite disc K loops geometry embed convex x.property y.property
  let s := reps.map (pulledSide (G:=J f) side o)
  have equiv := filled_relative_wall_side_equivariant disc K loops f
  have discrete : Discrete s := equivariant_wall_orbits_yield_discrete_seeds side o reps equiv fin
  obtain ⟨M,bounded⟩ := physical_wall_count_le_principal_wall_count side o reps hit equiv fin
  refine ⟨s,discrete,fun r=>?_,filled_relative_seed_side_has_germ disc K loops f o reps⟩
  have near (g : J f) (h : principalWallDistance s 1 g≤r) : (D).d o.val (g.val • o.val)≤M*(2*r) := by
    have le := relative_filled_distance_le_separators disc K loops geometry embed convex o.property
      (filled_bank_group_moves_site disc K loops g o.property)
    have count := bounded 1 g
    change (physicalSeparators side ((1 : J f) • o) (g • o)).ncard≤M*(2*principalWallDistance s 1 g) at count
    rw [one_smul,filled_relative_wall_separators_eq disc K loops f o (g • o)] at count
    exact le.trans (count.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))
  exact ((filled_metric_action_proper disc K loops L images o.val (M*(2*r))).preimage
    (f:=fun g : J f=>g.val) Subtype.val_injective.injOn).subset (fun g h=>near g h)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_has_proper_relative_seeds
