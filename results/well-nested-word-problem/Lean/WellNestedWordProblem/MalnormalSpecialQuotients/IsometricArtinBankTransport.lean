import WellNestedWordProblem.MalnormalSpecialQuotients.OccupiedArtinWallActions

/-! The oriented native bank of a translated unit edge is independent
of the chosen edge representative. The induced action on occupied
banks is obtained by transporting their halfspaces. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section

variable {L V G : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)]
variable (ir : ∀ a,¬E a a)
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)

include ir in
private theorem bank_of_closer_side {x y : sites X o} (unit : (metric X o).d x y=1) :
    ∃ b : OccupiedArtinBank X o,(artinBankHalfspace b.2)={u | (metric X o).d u x<(metric X o).d u y} := by
  obtain ⟨a,d,⟨first,last⟩|⟨first,last⟩⟩ := developed_metric_unit_is_native_edge unit
  · refine ⟨⟨a,d.nativeBank true⟩,?_⟩
    ext u
    rw [d.bank_halfspace_eq_closer ir]
    change (metric X o).d u d.initial<(metric X o).d u d.terminal ↔ _
    rw [first,last]
    rfl
  · refine ⟨⟨a,d.nativeBank false⟩,?_⟩
    ext u
    rw [d.bank_halfspace_eq_closer ir]
    change (metric X o).d u d.terminal<(metric X o).d u d.initial ↔ _
    rw [first,last]
    rfl

include ir iso in
theorem translated_occupied_bank_exists (g : G) (b : OccupiedArtinBank X o) :
    ∃ c : OccupiedArtinBank X o,(artinBankHalfspace c.2)=g • (artinBankHalfspace b.2) := by
  let d := b.2.representative
  let s := b.2.2
  have bank : d.nativeBank s=b.2 := Prod.ext (Subtype.ext b.2.representative_coset) rfl
  have unit : (metric X o).d d.initial d.terminal=1 := by
    rw [developed_artin_metric_is_separator_count ir,
      developed_artin_edge_crosses_its_wall (⟨b.1,d⟩ : ArtinDevelopedEdge X o),Set.ncard_singleton]
  let x := d.bankEndpoint s
  let y := d.bankEndpoint (!s)
  have near : (metric X o).d (g • x) (g • y)=1 := by
    rw [iso]
    dsimp [x,y,s]
    cases b.2.2
    · exact ((metric X o).symm d.terminal d.initial).trans unit
    · exact unit
  obtain ⟨c,read⟩ := bank_of_closer_side ir near
  refine ⟨c,?_⟩
  rw [read]
  ext z
  constructor
  · intro h
    refine ⟨g⁻¹ • z,?_ ,smul_inv_smul g z⟩
    rw [←bank,d.bank_halfspace_eq_closer ir]
    change (metric X o).d (g⁻¹ • z) x<(metric X o).d (g⁻¹ • z) y
    rw [←iso g (g⁻¹ • z) x,←iso g (g⁻¹ • z) y,smul_inv_smul]
    exact h
  · rintro ⟨z,here,rfl⟩
    rw [←bank,d.bank_halfspace_eq_closer ir] at here
    change (metric X o).d (g • z) (g • x)<(metric X o).d (g • z) (g • y)
    rwa [iso,iso]

include ir iso in
@[instance_reducible] def occupiedArtinBankAction : MulAction G (OccupiedArtinBank X o) where
  smul g b := (translated_occupied_bank_exists ir iso g b).choose
  one_smul b := by
    apply occupied_artin_bank_halfspace_injective ir
    change artinBankHalfspace (translated_occupied_bank_exists ir iso 1 b).choose.2=artinBankHalfspace b.2
    rw [(translated_occupied_bank_exists ir iso 1 b).choose_spec,one_smul]
  mul_smul g h b := by
    apply occupied_artin_bank_halfspace_injective ir
    change (artinBankHalfspace (translated_occupied_bank_exists ir iso (g*h) b).choose.2)=
      (artinBankHalfspace (translated_occupied_bank_exists ir iso g (translated_occupied_bank_exists ir iso h b).choose).choose.2)
    rw [(translated_occupied_bank_exists ir iso (g*h) b).choose_spec,
      (translated_occupied_bank_exists ir iso g (translated_occupied_bank_exists ir iso h b).choose).choose_spec,
      (translated_occupied_bank_exists ir iso h b).choose_spec,mul_smul]

def moveOccupiedArtinBank (g : G) (b : OccupiedArtinBank X o) : OccupiedArtinBank X o :=
  (occupiedArtinBankAction ir iso).smul g b

theorem occupied_bank_halfspace_natural (g : G) (b : OccupiedArtinBank X o) :
    letI := occupiedArtinBankAction ir iso
    (artinBankHalfspace (g • b).2)=g • (artinBankHalfspace b.2) :=
  (translated_occupied_bank_exists ir iso g b).choose_spec

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.occupied_bank_halfspace_natural
