import WellNestedWordProblem.CubicalGeometry.RelativeFilledBanks
import WellNestedWordProblem.CubicalGeometry.FilledConvexGates
import WellNestedWordProblem.CubicalGeometry.FilledWallDimension

/-! Four occupied sectors in a convex restriction give a square
at every common carrier vertex. The gate property gives the
finite Helly result needed for a whole transverse family. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2400000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "D" => (filledMetric disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)

include geometry embed in
theorem filled_finite_convex_helly {I : Type} (F : Finset I) (body : I→Set V)
    (convex : ∀ i,Convex D (body i))
    (pair : ∀ i∈F,∀ j∈F,(body i∩body j).Nonempty) :
    ∃ x : V,∀ i∈F,x∈body i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨filledVertex disc K ⟨principal seeds 1,SimpleGraph.Reachable.rfl⟩,fun _ h=>False.elim (Finset.notMem_empty _ h)⟩
  | @insert a S new ih =>
    obtain ⟨x,inOld⟩ := ih (fun i hi j hj=>pair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have live : (body a).Nonempty := by
      obtain ⟨y,left,_⟩ := pair a (Finset.mem_insert_self ..) a (Finset.mem_insert_self ..)
      exact ⟨y,left⟩
    obtain ⟨p,gate⟩ := filled_convex_gated disc K loops geometry embed (body a) live (convex a) x
    refine ⟨p,fun i hi=>?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact gate.1
    · obtain ⟨z,left,right⟩ := pair i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self ..)
      exact convex i x (inOld i hi) z left p (gate.2 z right).symm

def filledSectorSide (f : E) (d : Bool) : Set V := if d then Side f else (Side f)ᶜ

def filledWallsTransverseOn (S : Set V) (f g : E) : Prop :=
  ∀ a b : Bool,∃ x∈S,x∈filledSectorSide disc K loops f a ∧ x∈filledSectorSide disc K loops g b

theorem filled_sector_side_complement (f : E) (d : Bool) :
    filledSectorSide disc K loops f (!d)=(filledSectorSide disc K loops f d)ᶜ := by
  cases d <;> simp [filledSectorSide]

include geometry embed in
theorem filled_sector_side_convex (f : E) (d : Bool) : Convex D (filledSectorSide disc K loops f d) := by
  intro x hx y hy z between
  cases d
  · exact filled_opposite_directed_side_convex disc K loops geometry embed f hx hy between
  · exact filled_directed_side_convex disc K loops geometry embed f hx hy between

theorem filled_transverse_change_coorientation {S : Set V} {f g p q : E} (a b : Bool)
    (left : Side p=filledSectorSide disc K loops f a) (right : Side q=filledSectorSide disc K loops g b)
    (cross : filledWallsTransverseOn disc K loops S f g) :
    filledWallsTransverseOn disc K loops S p q := by
  intro i j
  have read (p f : E) (a : Bool) (left : Side p=filledSectorSide disc K loops f a) (i : Bool) :
      filledSectorSide disc K loops p i=filledSectorSide disc K loops f (if i then a else !a) := by
    cases i
    · change (Side p)ᶜ=filledSectorSide disc K loops f (!a)
      rw [filled_sector_side_complement,left]
    · exact left
  rw [read p f a left i,read q g b right j]
  exact cross _ _

include geometry embed in
theorem filled_relative_bank_visits_sector {S : Set V} (convex : Convex D S) {f g : E}
    (cross : filledWallsTransverseOn disc K loops S f g) (b : Bool) :
    ∃ x∈filledRelativeBank disc K loops S f,x∈filledSectorSide disc K loops g b := by
  obtain ⟨x,atX,inF,inG⟩ := cross true b
  obtain ⟨y,atY,outF,inG'⟩ := cross false b
  have yes : x∈Side f := inF
  have no : y∉Side f := outF
  obtain ⟨z,atZ,between⟩ := filled_bank_between_opposite_sides disc K loops geometry embed f yes no
  exact ⟨z,filled_bank_site_between_stays_relative disc K loops convex atX atY atZ no between,
    filled_sector_side_convex disc K loops geometry embed g b x inG y inG' z between⟩

include geometry embed in
theorem filled_transverse_relative_carriers_intersect {S : Set V} (convex : Convex D S) {f g : E}
    (cross : filledWallsTransverseOn disc K loops S f g) :
    (filledRelativeCarrier disc K loops S f∩filledRelativeCarrier disc K loops S g).Nonempty := by
  obtain ⟨x,atX,yes⟩ := filled_relative_bank_visits_sector disc K loops geometry embed convex cross true
  obtain ⟨y,atY,no⟩ := filled_relative_bank_visits_sector disc K loops geometry embed convex cross false
  obtain ⟨z,atZ,between⟩ := filled_bank_between_opposite_sides disc K loops geometry embed g yes no
  exact ⟨z,.inl (filled_relative_bank_convex disc K loops geometry embed S convex f x atX y atY z between),
    .inl (filled_bank_site_between_stays_relative disc K loops convex atX.1 atY.1 atZ no between)⟩

include geometry embed in
theorem filled_transverse_same_source_gives_corner {S : Set V} (convex : Convex D S) {e f : E}
    (cross : filledWallsTransverseOn disc K loops S e f) (source : Src e=Src f)
    (atX : Src e∈S) (atY : Dst e∈S) : FilledCornerTouch disc K e f := by
  have inBank : Src e∈filledRelativeBank disc K loops S e := ⟨atX,e,rfl,rfl,atY⟩
  obtain ⟨y,atZ,away⟩ := filled_relative_bank_visits_sector disc K loops geometry embed convex cross false
  have endOpposite : y∉Side f := away
  have relation := (filled_other_side_distance disc K loops).mp endOpposite
  have edge : (D).d (Src f) (Dst f)=1 := SimpleGraph.dist_eq_one_iff_adj.mpr (filled_germ_is_adjacent disc K f)
  have between : (D).d (Src e) (Dst f)+(D).d (Dst f) y=(D).d (Src e) y := by
    rw [source,edge]
    exact (Nat.add_comm ..).trans relation
  have endBank := filled_relative_bank_convex disc K loops geometry embed S convex e _ inBank _ atZ _ between
  exact filled_bank_direction_touches_crossing_germ disc K loops geometry embed source
    (filled_relative_bank_in_bank disc K loops endBank)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_transverse_same_source_gives_corner
