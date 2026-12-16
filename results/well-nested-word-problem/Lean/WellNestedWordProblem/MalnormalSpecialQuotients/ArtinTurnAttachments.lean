import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSameTurnBank
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCosetWallFibers

/-! Cutting one collar on the elevations of a fixed finite
hyperplane specifies its actual turn chambers and the unique
attachment chamber of every oriented bank. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {L V : Type} {E : L→L→Prop} {a : L} {X : Local E V} {o : V}
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTArtinTurnAttachments : MulAction (loops X o) (sites X o) := Development.deck X o

def turnCuts (d : DevelopedEdge X o a) : Set (Index E a) :=
  {c | ∃ e : DevelopedEdge X o a,wall X a e.projects=wall X a d.projects ∧
    (QuotientGroup.mk e.initial.val : Index E a)=c}

def finiteWallTurn (d : DevelopedEdge X o a) (C : Set (sites X o)) (r : sites X o) :
    Set (sites X o) :=
  turnChamber C (turnCuts d) r

theorem equal_turn_chambers_of_shared_point (C : Set (sites X o)) (walls : Set (Index E a))
    {r s v : sites X o} (left : v∈turnChamber C walls r) (right : v∈turnChamber C walls s) :
    turnChamber C walls r=turnChamber C walls s := by
  ext z
  have eq (q : Index E a) (mem : q∈walls) :
      physicalSide E a q r.val=physicalSide E a q s.val := (left.2 q mem).symm.trans (right.2 q mem)
  exact ⟨fun h=>⟨h.1,fun q mem=>(h.2 q mem).trans (eq q mem)⟩,
    fun h=>⟨h.1,fun q mem=>(h.2 q mem).trans (eq q mem).symm⟩⟩

theorem oriented_bank_attaches_to_unique_cut_chamber (ir : ¬ E a a) (d : DevelopedEdge X o a)
    (C : Set (sites X o)) (cuts : Set (Index E a)) (s : Bool) (occupied : (C∩d.turnBank s).Nonempty) :
    ∃! T : Set (sites X o),(∃ r∈C,T=turnChamber C cuts r) ∧ (T∩d.turnBank s).Nonempty := by
  obtain ⟨r,inC,inBank⟩ := occupied
  have root : r∈turnChamber C cuts r := ⟨inC,fun _ _=>rfl⟩
  refine ⟨turnChamber C cuts r,⟨⟨r,inC,rfl⟩,⟨r,root,inBank⟩⟩,?_⟩
  rintro T ⟨⟨v,_,rfl⟩,⟨z,inTurn,zBank⟩⟩
  have same : (QuotientGroup.mk r.val : Index E a)=QuotientGroup.mk z.val := inBank.trans zBank.symm
  have hit : z∈turnChamber C cuts r := turn_chamber_of_same_bank ir root inTurn.1 same
  exact equal_turn_chambers_of_shared_point C cuts inTurn hit

theorem oriented_bank_attaches_to_unique_turn (ir : ¬ E a a) (d : DevelopedEdge X o a)
    (C : Set (sites X o)) (s : Bool) (occupied : (C∩d.turnBank s).Nonempty) :
    ∃! T : Set (sites X o),(∃ r∈C,T=finiteWallTurn d C r) ∧ (T∩d.turnBank s).Nonempty :=
  oriented_bank_attaches_to_unique_cut_chamber ir d C (turnCuts d) s occupied

variable [Finite V]

private theorem wall_of_deck_translate (e : DevelopedEdge X o a) (k : loops X o) :
    wall X a (e.deckTranslate k).projects=wall X a e.projects := by
  let read := (Quot.mk (opposite X))
  apply congrArg read
  apply Subtype.ext
  change (a,proj X o (k • e.initial),proj X o (k • e.terminal))=
    (a,proj X o e.initial,proj X o e.terminal)
  rw [(Development.deck_fibers X o _ _).mpr ⟨k,rfl⟩,(Development.deck_fibers X o _ _).mpr ⟨k,rfl⟩]

theorem translate_turn_cut (d : DevelopedEdge X o a) (k : loops X o) {c : Index E a} :
    translateIndex E a k.val c∈turnCuts d ↔ c∈turnCuts d := by
  have forward (g : loops X o) {z : Index E a} (hit : z∈turnCuts d) :
      translateIndex E a g.val z∈turnCuts d := by
    obtain ⟨e,read,eq⟩ := hit
    refine ⟨e.deckTranslate g,(wall_of_deck_translate e g).trans read,?_⟩
    change (QuotientGroup.mk (g.val*e.initial.val) : Index E a)=translateIndex E a g.val z
    rw [←eq,translate_index_mk]
  refine ⟨fun h=>?_,forward k⟩
  have back := forward k⁻¹ h
  change translateIndex E a k.val⁻¹ (translateIndex E a k.val c)∈turnCuts d at back
  rwa [←translate_index_mul,inv_mul_cancel,translate_index_one] at back

theorem finite_wall_turn_natural (d : DevelopedEdge X o a) (C : Set (sites X o)) (k : loops X o)
    (r v : sites X o) :
    k • v∈finiteWallTurn d (k • C) (k • r) ↔ v∈finiteWallTurn d C r := by
  have signs (c : Index E a) :
      physicalSide E a (translateIndex E a k.val c) (k • v : sites X o).val=
        physicalSide E a (translateIndex E a k.val c) (k • r : sites X o).val ↔
      physicalSide E a c v.val=physicalSide E a c r.val := by
    change physicalSide E a (translateIndex E a k.val c) (k.val*v.val)=
        physicalSide E a (translateIndex E a k.val c) (k.val*r.val) ↔
      physicalSide E a c v.val=physicalSide E a c r.val
    simpa only [ne_eq,not_not] using not_congr (physical_separation_translate a k.val c v.val r.val)
  constructor
  · intro inside
    refine ⟨(Set.smul_mem_smul_set_iff.mp inside.1),?_⟩
    intro c cut
    exact (signs c).mp (inside.2 _ ((translate_turn_cut d k).mpr cut))
  · intro inside
    refine ⟨Set.smul_mem_smul_set inside.1,?_⟩
    intro c hit
    let z := translateIndex E a k.val⁻¹ c
    have z_cut : z∈turnCuts d := (translate_turn_cut d k⁻¹).mpr hit
    have eq : translateIndex E a k.val z=c := by
      dsimp [z]
      rw [←translate_index_mul,mul_inv_cancel,translate_index_one]
    rw [←eq]
    exact (signs z).mpr (inside.2 z z_cut)

theorem turn_attachments_separated (ir : ¬ E a a) (R : ℕ) (wide : WallOriginsSeparate X o (R+2))
    (d u v : DevelopedEdge X o a) (left : wall X a u.projects=wall X a d.projects)
    (right : wall X a v.projects=wall X a d.projects)
    (C : Set (sites X o)) {r x y : sites X o} {s t : Bool}
    (different : (u.physicalWall,s)≠(v.physicalWall,t))
    (atX : x∈u.turnBank s∩finiteWallTurn d C r) (atY : y∈v.turnBank t∩finiteWallTurn d C r) :
    R<(metric X o).d x y := by
  by_contra! close
  exact different (short_turn_path_returns_to_same_bank ir R wide u v (left.trans right.symm)
    (walls:=turnCuts d) ⟨u,left,rfl⟩ atX.1 atY.1 atX.2 atY.2 close)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.turn_attachments_separated
