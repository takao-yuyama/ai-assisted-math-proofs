import WellNestedWordProblem.CubicalGeometry.FilledWallSupportConvex
import WellNestedWordProblem.CubicalGeometry.OppositeFilledBanks

/-! Restrict wall carriers to a convex subgraph. The bank of
a wall in the restriction consists of sites whose crossing
mate is also in the subgraph. Both banks and their union are
convex in the ambient graph. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge SimpleGraph
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2100000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "D" => (filledMetric disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)

theorem filled_bank_mate_isometric (f : E) (a b : Bank f) :
    (D).d (filledBankMate disc K loops f a).val (filledBankMate disc K loops f b).val=(D).d a.val b.val := by
  obtain ⟨e,atA,mateA,left⟩ := filled_bank_mate_has_crossing disc K loops f a
  obtain ⟨g,atB,mateB,right⟩ := filled_bank_mate_has_crossing disc K loops f b
  have orient : Side g=Side e := right.trans left.symm
  have inside : Src g∈Side e := orient ▸ filled_directed_side_has_source disc K loops g
  have outside : Dst g∉Side e := by
    have out := filled_directed_side_excludes_target disc K loops g
    rwa [orient] at out
  have equal := (filled_crossing_edge_lengths disc K loops inside outside).1
  change (H).dist (Dst e) (Dst g)=(H).dist (Src e) (Src g) at equal
  rwa [atA,mateA,atB,mateB] at equal

def filledRelativeBank (S : Set V) (f : E) : Set V :=
  {x | x∈S ∧ ∃ e : E,Src e=x ∧ Side e=Side f ∧ Dst e∈S}

def filledRelativeCarrier (S : Set V) (f : E) : Set V :=
  filledRelativeBank disc K loops S f ∪ filledRelativeBank disc K loops S (Rev f)

theorem filled_relative_bank_in_bank {S : Set V} {f : E} :
    filledRelativeBank disc K loops S f⊆Bank f :=
  fun _ ⟨_,e,atE,align,_⟩=>⟨e,atE,align⟩

theorem filled_relative_bank_iff_mate {S : Set V} {f : E} (x : Bank f) :
    x.val∈filledRelativeBank disc K loops S f ↔
    x.val∈S ∧ (filledBankMate disc K loops f x).val∈S := by
  constructor
  · rintro ⟨left,e,source,side,right⟩
    exact ⟨left,(filled_bank_mate_of_crossing disc K loops f x source side).symm ▸ right⟩
  · rintro ⟨left,right⟩
    obtain ⟨e,source,mate,side⟩ := filled_bank_mate_has_crossing disc K loops f x
    exact ⟨left,e,source,side,mate.symm ▸ right⟩

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_relative_bank_convex (S : Set V) (convex : Convex D S) (f : E) :
    Convex D (filledRelativeBank disc K loops S f) := by
  intro x atX y atY z between
  let a : Bank f := ⟨x,filled_relative_bank_in_bank disc K loops atX⟩
  let b : Bank f := ⟨y,filled_relative_bank_in_bank disc K loops atY⟩
  let c : Bank f := ⟨z,filled_wall_bank_convex disc K loops geometry embed f a.property b.property between⟩
  obtain ⟨xS,xMate⟩ := (filled_relative_bank_iff_mate disc K loops a).mp atX
  obtain ⟨yS,yMate⟩ := (filled_relative_bank_iff_mate disc K loops b).mp atY
  refine (filled_relative_bank_iff_mate disc K loops c).mpr ⟨convex x xS y yS z between,?_⟩
  apply convex _ xMate _ yMate
  rw [filled_bank_mate_isometric,filled_bank_mate_isometric,filled_bank_mate_isometric]
  exact between

theorem filled_bank_site_between_stays_relative {S : Set V} (convex : Convex D S)
    {f : E} {x y z : V} (inX : x∈S) (inY : y∈S) (atZ : z∈Bank f)
    (outY : y∉Side f) (between : (D).d x z+(D).d z y=(D).d x y) :
    z∈filledRelativeBank disc K loops S f := by
  let a : Bank f := ⟨z,atZ⟩
  obtain ⟨e,source,mate,side⟩ := filled_bank_mate_has_crossing disc K loops f a
  have out : y∉Side e := by rwa [side]
  have one : (D).d z (Dst e)=1 := by
    have adj := filled_germ_is_adjacent disc K e
    change (H).Adj (Src e) (Dst e) at adj
    rw [source] at adj
    exact dist_eq_one_iff_adj.mpr adj
  have moving : (D).d (Dst e) y+1=(D).d z y := by
    have eq := (filled_other_side_distance disc K loops).mp out
    rwa [source] at eq
  have tri := (D).triangle x z (Dst e)
  have reverse := (D).triangle x (Dst e) y
  have inBoth : (D).d x (Dst e)+(D).d (Dst e) y=(D).d x y := by omega
  exact ⟨convex x inX y inY z between,e,source,side,convex x inX y inY (Dst e) inBoth⟩

include geometry embed in
theorem filled_relative_carrier_convex (S : Set V) (convex : Convex D S) (f : E) :
    Convex D (filledRelativeCarrier disc K loops S f) := by
  have mixed {x y z : V} (atX : x∈filledRelativeBank disc K loops S f)
      (atY : y∈filledRelativeBank disc K loops S (Rev f))
      (between : (D).d x z+(D).d z y=(D).d x y) : z∈filledRelativeCarrier disc K loops S f := by
    have xInA := filled_relative_bank_in_bank disc K loops atX
    have yInB := filled_relative_bank_in_bank disc K loops atY
    have carrier := filled_two_banks_convex disc K loops geometry embed f x (.inl xInA) y (.inr yInB) z between
    rcases carrier with atZ|atZ
    · have side : y∉Side f := by
        have h := filled_wall_bank_in_side disc K loops (Rev f) yInB
        rwa [filled_reverse_directed_side] at h
      exact .inl (filled_bank_site_between_stays_relative disc K loops convex atX.1 atY.1 atZ side between)
    · have side : x∉Side (Rev f) := by
        have h := filled_wall_bank_in_side disc K loops f xInA
        rw [filled_reverse_directed_side]
        exact fun no=>no h
      have flip : (D).d y z+(D).d z x=(D).d y x := by
        rw [(D).symm y z,(D).symm z x,(D).symm y x,Nat.add_comm,between]
      exact .inr (filled_bank_site_between_stays_relative disc K loops convex atY.1 atX.1 atZ side flip)
  intro x atX y atY z between
  rcases atX with l|r <;> rcases atY with a|b
  · exact .inl (filled_relative_bank_convex disc K loops geometry embed S convex f x l y a z between)
  · exact mixed l b between
  · have flip : (D).d y z+(D).d z x=(D).d y x := by
      rw [(D).symm y z,(D).symm z x,(D).symm y x,Nat.add_comm,between]
    exact mixed a r flip
  · exact .inr (filled_relative_bank_convex disc K loops geometry embed S convex (Rev f) x r y b z between)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_relative_bank_convex
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_relative_carrier_convex
