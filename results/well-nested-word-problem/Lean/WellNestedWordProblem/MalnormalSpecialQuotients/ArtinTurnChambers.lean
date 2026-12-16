import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankPositiveEdges
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexWallOrigins

/-! In a convex collar, cutting on the elevations of one finite
hyperplane gives convex turn chambers. The two banks of any
cut wall attach to different chambers, and each individual
bank remains on a single side of every wall of that colour. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {L V : Type} {E : L→L→Prop} {a : L} {X : Local E V} {o : V}

def turnChamber (C : Set (sites X o)) (walls : Set (Index E a)) (root : sites X o) :
    Set (sites X o) :=
  {x∈C | ∀ q∈walls,physicalSide E a q x.val=physicalSide E a q root.val}

theorem turn_chamber_convex (ir : ¬ E a a) {C : Set (sites X o)}
    (convexC : Convex (metric X o) C) (walls : Set (Index E a)) (root : sites X o) :
    Convex (metric X o) (turnChamber C walls root) := by
  rintro x ⟨insideX,readX⟩ y ⟨insideY,readY⟩ z close
  refine ⟨convexC x insideX y insideY z close,?_⟩
  intro q mem
  exact physical_side_convex E a q ir (physicalSide E a q root.val)
    x.val (readX q mem) y.val (readY q mem) z.val close

theorem turn_chamber_of_same_bank (ir : ¬ E a a) {C : Set (sites X o)}
    {walls : Set (Index E a)} {r x y : sites X o}
    (atX : x∈turnChamber C walls r) (atY : y∈C)
    (same : (QuotientGroup.mk x.val : Index E a)=QuotientGroup.mk y.val) :
    y∈turnChamber C walls r :=
  ⟨atY,fun q mem=>(physical_side_constant_on_link_coset E a q ir same).symm.trans (atX.2 q mem)⟩

def DevelopedEdge.turnBank (d : DevelopedEdge X o a) (plus : Bool) : Set (sites X o) :=
  positiveWallBank X o a (QuotientGroup.mk (if plus then d.initial.val else d.terminal.val))

theorem DevelopedEdge.turn_bank_convex (d : DevelopedEdge X o a) (plus : Bool) :
    Convex (metric X o) (d.turnBank plus) :=
  positive_wall_bank_convex X o a _

theorem opposite_banks_in_distinct_turn_chambers (ir : ¬ E a a) (d : DevelopedEdge X o a)
    (C : Set (sites X o)) {walls : Set (Index E a)}
    (cut : (QuotientGroup.mk d.initial.val : Index E a)∈walls)
    {r x y : sites X o} (left : x∈d.turnBank true) (right : y∈d.turnBank false)
    (inside : x∈turnChamber C walls r) (inside' : y∈turnChamber C walls r) : False := by
  classical
  let q : Index E a := QuotientGroup.mk d.initial.val
  have hx := physical_side_constant_on_link_coset E a q ir
    (show (QuotientGroup.mk x.val : Index E a)=QuotientGroup.mk d.initial.val from left)
  have hy := physical_side_constant_on_link_coset E a q ir
    (show (QuotientGroup.mk y.val : Index E a)=QuotientGroup.mk d.terminal.val from right)
  have sides := (inside.2 q cut).trans (inside'.2 q cut).symm
  rw [hx,hy] at sides
  have jump := physical_side_step E a q d.initial.val a true
  rw [show letter E (a,true)=gen E a from rfl,←d.advance] at jump
  have edge : crossesPhysical E a q a true d.initial.val := ⟨rfl,rfl⟩
  rw [ite_eq_left edge] at jump
  rw [jump] at sides
  have different (s : Bool) : s≠!s := by cases s <;> decide
  exact different _ sides

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.opposite_banks_in_distinct_turn_chambers
