import WellNestedWordProblem.MalnormalSpecialQuotients.OccupiedBankParity
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOuterCollarTurns

/-! The turn cells can be read from the occupied bank partitions
and the finite hyperplane labels. This presentation does not use
the choice of sign attached to an Artin generator. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V} [Finite V]
variable (ir : ∀ a,¬E a a)
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)

def occupiedBankLabel (b : OccupiedArtinBank X o) : L×Hyperplane X :=
  (b.1,wall X b.1 b.2.representative.projects)

def occupiedBankActive (i : I) (b : OccupiedArtinBank X o) : Prop := active b.1 i b.2.1.val

theorem occupied_bank_label_of_edge {a : L} (d : DevelopedEdge X o a) (s : Bool) :
    occupiedBankLabel (⟨a,d.nativeBank s⟩ : OccupiedArtinBank X o)=(a,wall X a d.projects) := by
  exact Prod.ext rfl (developed_physical_wall_has_unique_label d (d.nativeBank s).representative
    (d.bank_representative_physical s))

private theorem partition_from_selected_cut {a : L} (i : I) (d : DevelopedEdge X o a)
    (x r : sites X o) (same : ∀ q∈selectedTurnCuts (active a i) d,
      physicalSide E a q x.val=physicalSide E a q r.val)
    (b : OccupiedArtinBank X o) (read : occupiedBankLabel b=(a,wall X a d.projects))
    (isActive : occupiedBankActive active i b) :
    (x∈artinBankHalfspace b.2 ↔ r∈artinBankHalfspace b.2) := by
  obtain ⟨l,u⟩ := b
  have eq : l=a := congrArg Prod.fst read
  subst l
  have label : wall X a u.representative.projects=wall X a d.projects := congrArg Prod.snd read
  have on : active a i (QuotientGroup.mk u.representative.initial.val) := by
    rw [u.representative_coset]
    exact isActive
  obtain match_ := same _ ((selected_turn_cut_of_edge (active a i) d u.representative).mpr ⟨label,on⟩)
  change physicalSide E a (QuotientGroup.mk u.representative.initial.val) x.val=
    physicalSide E a (QuotientGroup.mk u.representative.initial.val) (u.representative.bankEndpoint u.2).val ↔ _
  rw [match_]
  rfl

include ir in
theorem selected_turn_region_iff_occupied_reads {a : L} (i : I) (d : DevelopedEdge X o a)
    (r x : sites X o) :
    x∈turnChamber (C i) (selectedTurnCuts (active a i) d) r ↔
      x∈C i ∧ ∀ b : OccupiedArtinBank X o,
        occupiedBankLabel b=(a,wall X a d.projects) → occupiedBankActive active i b →
        (x∈artinBankHalfspace b.2 ↔ r∈artinBankHalfspace b.2) := by
  constructor
  · intro hx
    exact ⟨hx.1,partition_from_selected_cut active i d x r hx.2⟩
  · rintro ⟨inside,test⟩
    refine ⟨inside,?_⟩
    rintro q ⟨⟨u,read,atQ⟩,on⟩
    let b : OccupiedArtinBank X o := ⟨a,u.nativeBank true⟩
    have c : occupiedBankActive active i b := by
      change active a i (QuotientGroup.mk u.initial.val)
      exact atQ.symm ▸ on
    have label : occupiedBankLabel b=(a,wall X a d.projects) :=
      (occupied_bank_label_of_edge u true).trans (congrArg (Prod.mk a) read)
    have eq := test b label c
    have half (z : sites X o) : z∈artinBankHalfspace b.2 ↔
        developedArtinSign u.physicalWall z=developedArtinSign u.physicalWall (u.bankEndpoint true) :=
      u.bank_halfspace_reads ir true z
    rw [half,half] at eq
    have same : ∀ (p q r : Bool),(p=r ↔ q=r) → p=q := by decide
    exact atQ ▸ same _ _ _ eq

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.selected_turn_region_iff_occupied_reads
