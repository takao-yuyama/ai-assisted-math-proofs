import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOuterCollarTurns
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedWallLinearSeparation

/-! The actual joined Artin side assignments extend to the outer
collar. Turn walls are constant there, and a surviving horizontal
wall keeps the same side differences as its native bank. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Classical
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M : ℕ}

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Sign" => (developedBankSign (X:=X) (o:=o))
local notation "Turn" => (selectedTurnSetForWall C active ir convex overlap wide)

def artinOuterWallSide (base : sites X o) (w : Joined) (x : CollaredSites C) : Bool :=
  correctedWallSide (fun c y=>classParity Classify Sign c base y) Turn w x

theorem artin_outer_wall_separators_finite [Finite L] (base : sites X o) (x y : CollaredSites C) :
    (physicalSeparators (artinOuterWallSide C active ir convex overlap wide base) x y).Finite := by
  apply corrected_wall_separators_finite _ Turn
  · intro x y
    apply ((developed_bank_separators_finite x y).image Classify).subset
    intro c entry
    have h : classParity Classify Sign c base x≠classParity Classify Sign c base y := entry
    have different : classParity Classify Sign c x y≠0 := by
      intro no
      apply h
      rw [class_parity_triangle Classify Sign developed_bank_separators_finite c base x y,no,add_zero]
    exact parity_changed_class_support Classify Sign x y different
  · intro i v
    exact selected_turn_corrections_finite C active ir convex overlap wide i v.val

theorem artin_outer_turn_side_constant
    (hyp : Rips.FourPoint (metric X o) δ) (back : ∀ a i,(S a).NoBacktrackingAt i)
    (base : sites X o) {a : L} {i : I} (d : DevelopedEdge X o a) {r : sites X o} (root : r∈C i)
    (b : ArtinNativeBank X o a) (attached : (S a).attach b (selectedTurnOf C (active a) i d r root))
    (x y : C i) :
    let c : Joined := some ⟨a,(S a).wallClass b⟩
    artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,x⟩)=
      artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,y⟩) := by
  let c : Joined := some ⟨a,(S a).wallClass b⟩
  let t := selectedTurnOf C (active a) i d r root
  let U := turnChamber (C i) (selectedTurnCuts (active a i) d) r
  have read : Turn c i=U :=
    selected_turn_set_of_assigned_turn C active ir convex overlap wide back
      (t:=(⟨a,t⟩ : AllSelectedArtinTurns C active)) ⟨rfl,b,attached,rfl⟩
  have same := artin_joined_wall_parity_on_collar C active ir convex overlap wide hyp d root
    (back a i) b attached x.property y.property
  change classParity Classify Sign c x.val y.val=chamberFlag U x.val-chamberFlag U y.val at same
  have data := corrected_wall_parity_on_outer_collar
    (fun c y=>classParity Classify Sign c base y) Turn c i x y (by
      rw [read,class_parity_triangle Classify Sign developed_bank_separators_finite c base x.val y.val,same,
        ←add_sub_assoc])
  change decide (_=1)=decide (_=1)
  rw [data]

theorem selected_turn_set_empty_for_horizontal_bank
    (back : ∀ a i,(S a).NoBacktrackingAt i) {a : L} {i : I}
    (d : DevelopedEdge X o a) (s : Bool) (unturned : ¬active a i (QuotientGroup.mk d.initial.val))
    (touch : ((d.nativeBank s).sites∩C i).Nonempty) :
    Turn (Classify (d.physicalWall,s)) i=∅ := by
  have no : ¬∃ t,WallTurnAt C active ir convex overlap wide (Classify (d.physicalWall,s)) i t := by
    rintro ⟨⟨b,t⟩,ti,w,attached,eq⟩
    rw [classify_native_bank_of_edge] at eq
    have gen : a=b := (Sigma.mk.inj_iff.mp (Option.some.inj eq)).1
    subst b
    have same : (S a).wallClass w=(S a).wallClass (d.nativeBank s) :=
      (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj eq)).2).symm
    have matchCollar : t.1=i := ti
    have near : ((d.nativeBank s).sites∩C t.1).Nonempty := matchCollar.symm ▸ touch
    have locally := (S a).attaches_of_same_wall_at_collar (back a t.1) attached same near
    have activeHere : active a t.1 (QuotientGroup.mk d.initial.val) := locally.1
    exact unturned (matchCollar ▸ activeHere)
  unfold selectedTurnSetForWall
  split
  · exact (no ‹_›).elim
  · rfl

theorem artin_outer_horizontal_side_changes_iff
    (back : ∀ a i,(S a).NoBacktrackingAt i)
    (base : sites X o) {a : L} {i : I} (d : DevelopedEdge X o a) (s : Bool)
    (unturned : ¬active a i (QuotientGroup.mk d.initial.val)) (touch : ((d.nativeBank s).sites∩C i).Nonempty)
    (x y : C i) :
    let c := Classify (d.physicalWall,s)
    artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,x⟩)≠
      artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,y⟩) ↔
    developedArtinSign d.physicalWall x.val≠developedArtinSign d.physicalWall y.val := by
  let c := Classify (d.physicalWall,s)
  have empty : Turn c i=∅ :=
    selected_turn_set_empty_for_horizontal_bank C active ir convex overlap wide back d s unturned touch
  have identify (v : C i) :
      artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,v⟩)=joinedArtinSide Classify base c v.val := by
    unfold artinOuterWallSide correctedWallSide joinedArtinSide
    rw [corrected_wall_parity_of_unturned_collar _ _ c i v empty]
  change artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,x⟩)≠
    artinOuterWallSide C active ir convex overlap wide base c (.inr ⟨i,y⟩) ↔ _
  rw [identify x,identify y,joined_artin_side_diff_iff]
  have parity := artin_joined_horizontal_wall_parity_on_collar C active ir convex overlap wide
    (back a i) d s unturned touch x.property y.property
  change classParity Classify Sign c x.val y.val=_ at parity
  rw [parity]
  by_cases different : developedArtinSign d.physicalWall x.val≠developedArtinSign d.physicalWall y.val
  · simp [different]
  · simp [different]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artin_outer_wall_separators_finite
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artin_outer_horizontal_side_changes_iff
