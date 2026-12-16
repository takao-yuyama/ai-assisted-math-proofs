import WellNestedWordProblem.CubicalGeometry.FilledWallProximity
import WellNestedWordProblem.CubicalGeometry.BoundaryColorContinuation

/-! The graph on a wall bank obtained by cutting along lower-colour
walls depends only on the descending type of the boundary wall.
The colours are read on a label set, in particular on the wall orbits
of a second filling. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.WallColoring
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Support" => (filledWallSupport disc K loops)
local notation "D" => (filledMetric disc K loops)

theorem filled_wall_of_reverse_germ (e : FilledOrbitGerm disc K) :
    Wall (reverseFilledGerm disc K e)=Wall e := by
  unfold filledWallOfGerm
  rw [←filled_wall_complement_of_germ]
  exact Quotient.sound (Or.inr rfl)

theorem filled_tangent_edge_has_different_wall {e f : FilledOrbitGerm disc K}
    (source : Src e∈Bank f) (toward : Dst e∈Bank f) :
    Wall e ≠ Wall f := by
  intro same
  have left : Src e∈Side f := filled_wall_bank_in_side disc K loops f source
  have right : Dst e∈Side f := filled_wall_bank_in_side disc K loops f toward
  have rel : orientedWallOfFilledGerm disc K loops e = orientedWallOfFilledGerm disc K loops f ∨
      orientedWallOfFilledGerm disc K loops e =
        filledWallComplement disc K loops (orientedWallOfFilledGerm disc K loops f) := Quotient.exact same
  rcases rel with direct | reversed
  · have eq : Side e = Side f := congrArg Subtype.val direct
    exact filled_directed_side_excludes_target disc K loops e (eq.symm ▸ right)
  · have eq : Side e = (Side f)ᶜ := congrArg Subtype.val reversed
    have outside : Src e∉Side f := by
      change Src e∈(Side f)ᶜ
      rw [←eq]
      exact filled_directed_side_has_source disc K loops e
    exact outside left

theorem filled_tangent_edge_wall_near {e f : FilledOrbitGerm disc K} (r : ℕ)
    (source : Src e∈Bank f) (toward : Dst e∈Bank f) :
    (filledWallProximity disc K loops r).Adj (Wall f) (Wall e) := by
  have distinct := filled_tangent_edge_has_different_wall disc K loops source toward
  obtain ⟨g,base,match_⟩ := source
  have side : orientedWallOfFilledGerm disc K loops g = orientedWallOfFilledGerm disc K loops f :=
    Subtype.ext match_
  have same := congrArg (unorientedFilledWall disc K loops) side
  have atF : Src e∈Support (Wall f) :=
    (filled_wall_support_has_crossing_germ disc K loops _ _).mpr ⟨g,base,same⟩
  have atE : Src e∈Support (Wall e) :=
    (filled_wall_support_has_crossing_germ disc K loops _ _).mpr ⟨e,rfl,rfl⟩
  exact ⟨distinct.symm,Src e,atF,Src e,atE,by rw [(D).refl]; omega⟩

def filledBankCutGraph (f : FilledOrbitGerm disc K) (keep : W→Prop) : SimpleGraph (Bank f) where
  Adj a b := ∃ e : FilledOrbitGerm disc K, Src e=a.val ∧ Dst e=b.val ∧ keep (Wall e)
  symm := ⟨fun a b edge => by
    obtain ⟨e,source,toward,valid⟩ := edge
    refine ⟨reverseFilledGerm disc K e,?_,?_,?_⟩
    · exact (filled_germ_reverse_source disc K e).trans toward
    · exact (filled_germ_reverse_target disc K e).trans source
    · rwa [filled_wall_of_reverse_germ]⟩
  loopless := ⟨fun a ⟨e,source,toward,_⟩ => by
    have adjacent : (H).Adj (Src e) (Dst e) := filled_germ_is_adjacent disc K e
    exact adjacent.ne (source.trans toward.symm)⟩

theorem higher_color_iff_of_same_boundary_type
    {Z : Type} {n : ℕ} (N : Z→Finset Z) (k : ℕ) (c d : Z→Fin n) (v w : Z)
    (near : w∈N v) (same : Same N (k+1) c d v)
    (properC : c v ≠ c w) (properD : d v ≠ d w) :
    c v < c w ↔ d v < d w := by
  have depth : c v=d v := same.color N
  constructor
  · intro high
    by_contra! notHigh
    have low : d w < d v := lt_of_le_of_ne notHigh properD.symm
    have kept := (same.2 w near (Or.inr low)).color N
    exact (not_lt_of_ge notHigh) (depth ▸ kept ▸ high)
  · intro high
    by_contra! notHigh
    have low : c w < c v := lt_of_le_of_ne notHigh properC.symm
    have kept := (same.2 w near (Or.inl low)).color N
    exact (not_lt_of_ge notHigh) (depth.symm ▸ kept.symm ▸ high)

theorem filled_bank_cut_graph_eq_of_boundary_type
    {Z : Type} {n : ℕ} (label : W→Z) (N : Z→Finset Z) (r k : ℕ)
    (near : ∀ e f,(filledWallProximity disc K loops r).Adj e f → label f∈N (label e))
    (f : FilledOrbitGerm disc K) (c d : Z→Fin n)
    (properC : ∀ x y,y∈N x → c x≠c y) (properD : ∀ x y,y∈N x → d x≠d y)
    (same : Same N (k+1) c d (label (Wall f))) :
    filledBankCutGraph disc K loops f (fun w=>c (label (Wall f)) < c (label w)) =
      filledBankCutGraph disc K loops f (fun w=>d (label (Wall f)) < d (label w)) := by
  have agreement {e : FilledOrbitGerm disc K} (s : Src e∈Bank f) (t : Dst e∈Bank f) :
      c (label (Wall f)) < c (label (Wall e)) ↔ d (label (Wall f)) < d (label (Wall e)) := by
    have next := near _ _ (filled_tangent_edge_wall_near disc K loops r s t)
    exact higher_color_iff_of_same_boundary_type N k c d _ _ next same (properC _ _ next) (properD _ _ next)
  ext a b
  constructor <;> rintro ⟨e,source,toward,keep⟩
  · exact ⟨e,source,toward,(agreement (source.symm ▸ a.property) (toward.symm ▸ b.property)).mp keep⟩
  · exact ⟨e,source,toward,(agreement (source.symm ▸ a.property) (toward.symm ▸ b.property)).mpr keep⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_cut_graph_eq_of_boundary_type
