import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnBankRecognition

/-! Transport a turn through the isometric action on its banks.
The existence of the translated turn is enough for transporting
bank chains and does not require choosing representatives compatibly. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I]
variable (ir : ∀ a,¬E a a)
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)

local notation "BAct" => (occupiedArtinBankAction ir iso)
local notation "BMove" => (moveOccupiedArtinBank ir iso)

variable (collars : ∀ (g : G) i (x : sites X o),g • x∈C (g • i) ↔ x∈C i)
variable (labels : ∀ (g : G) (b c : OccupiedArtinBank X o),
  occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b)=occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g c) ↔ occupiedBankLabel b=occupiedBankLabel c)
variable (chosen : ∀ (g : G) i (b : OccupiedArtinBank X o),
  occupiedBankActive active (g • i) (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b) ↔ occupiedBankActive active i b)

def selectedTurnLabel (t : AllSelectedArtinTurns C active) : L×Hyperplane X :=
  (t.1,t.2.2.val.1)

def selectedTurnRegion (t : AllSelectedArtinTurns C active) : Set (sites X o) := t.2.2.val.2

def occupiedBankAttaches (b : OccupiedArtinBank X o) (t : AllSelectedArtinTurns C active) : Prop :=
  occupiedBankActive active t.2.1 b ∧ occupiedBankLabel b=selectedTurnLabel C active t ∧
    (occupiedBankSupport b∩selectedTurnRegion C active t).Nonempty

include collars labels chosen in
theorem translated_selected_turn_from_bank (g : G) (t : AllSelectedArtinTurns C active)
    (b : OccupiedArtinBank X o) (read : occupiedBankLabel b=selectedTurnLabel C active t) :
    ∃ t' : AllSelectedArtinTurns C active,t'.2.1=g • t.2.1 ∧
      occupiedBankLabel (BMove g b)=selectedTurnLabel C active t' ∧
      ∀ x,g • x∈selectedTurnRegion C active t' ↔ x∈selectedTurnRegion C active t := by
  letI := BAct
  obtain ⟨a,i,P⟩ := t
  obtain ⟨d,tag,r,hr,region⟩ := P.property
  let u : OccupiedArtinBank X o := ⟨a,d.nativeBank true⟩
  have old : occupiedBankLabel u=selectedTurnLabel C active (⟨a,i,P⟩ : AllSelectedArtinTurns C active) :=
    (occupied_bank_label_of_edge d true).trans (congrArg (Prod.mk a) tag)
  let v := BMove g u
  let f := v.2.representative
  let t' : AllSelectedArtinTurns C active :=
    ⟨v.1,selectedTurnOf C (active v.1) (g • i) f (g • r) ((collars g i r).mpr hr)⟩
  refine ⟨t',rfl,?_ ,?_⟩
  · exact (labels g b u).mpr (read.trans old.symm)
  · intro x
    change g • x∈turnChamber (C (g • i)) (selectedTurnCuts (active v.1 (g • i)) f) (g • r) ↔ x∈P.val.2
    rw [region,selected_turn_region_iff_occupied_reads ir C active,
      selected_turn_region_iff_occupied_reads ir C active,collars g i x]
    have same (c : OccupiedArtinBank X o) (z : sites X o) :
        g • z∈artinBankHalfspace (BMove g c).2 ↔ z∈artinBankHalfspace c.2 := by
      change g • z∈artinBankHalfspace (g • c).2 ↔ z∈artinBankHalfspace c.2
      rw [occupied_bank_halfspace_natural ir iso]
      exact Set.smul_mem_smul_set_iff
    have tagOld : occupiedBankLabel u=(a,wall X a d.projects) := occupied_bank_label_of_edge d true
    have tagNew : occupiedBankLabel (BMove g u)=(v.1,wall X v.1 f.projects) := rfl
    apply and_congr_right
    intro _
    constructor
    · intro all c lab on
      have ck := (labels g c u).mpr (lab.trans tagOld.symm)
      have h := all (BMove g c) (ck.trans tagNew) ((chosen g i c).mpr on)
      rwa [same,same] at h
    · intro all c lab on
      obtain ⟨k,rfl⟩ := (MulAction.toPerm g).surjective c
      have read := (labels g k u).mp (lab.trans tagNew.symm)
      have h := all k (read.trans tagOld) ((chosen g i k).mp on)
      exact (same k x).trans (h.trans (same k r).symm)

include collars labels chosen in
theorem common_attachment_translates (g : G) (b c : OccupiedArtinBank X o)
    (t : AllSelectedArtinTurns C active)
    (hb : occupiedBankAttaches C active b t) (hc : occupiedBankAttaches C active c t) :
    ∃ t' : AllSelectedArtinTurns C active,t'.2.1=g • t.2.1 ∧
      occupiedBankAttaches C active (BMove g b) t' ∧ occupiedBankAttaches C active (BMove g c) t' ∧
      ∀ x,g • x∈selectedTurnRegion C active t' ↔ x∈selectedTurnRegion C active t := by
  letI := BAct
  obtain ⟨u,place,name,read⟩ :=
    translated_selected_turn_from_bank ir iso C active collars labels chosen g t b hb.2.1
  have moved (k : OccupiedArtinBank X o) (atT : occupiedBankAttaches C active k t) :
      occupiedBankAttaches C active (BMove g k) u := by
    have rightName := (labels g k b).mpr (atT.2.1.trans hb.2.1.symm)
    refine ⟨place.symm ▸ (chosen g t.2.1 k).mpr atT.1,rightName.trans name,?_⟩
    obtain ⟨x,hx,ht⟩ := atT.2.2
    have support : g • x∈occupiedBankSupport (BMove g k) := by
      change g • x∈occupiedBankSupport (g • k)
      rw [occupied_bank_support_natural ir iso]
      exact Set.smul_mem_smul_set hx
    exact ⟨g • x,support,(read x).mpr ht⟩
  exact ⟨u,place,moved b hb,moved c hc,read⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.common_attachment_translates
