import WellNestedWordProblem.MalnormalSpecialQuotients.IsometricArtinBankTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnBankSpacing

/-! The support of an occupied bank consists of the vertices
on its side which admit a unit step to the other side. This
makes the support equivariant under the metric action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section

variable {L V : Type} {E : L→L→Prop} {X : Local E V} {o : V} [Finite V] [Fintype L]
variable (ir : ∀ a,¬E a a)

def occupiedBankSupport (b : OccupiedArtinBank X o) : Set (sites X o) := b.2.sites

include ir in
private theorem bank_at_edge_on_same_wall {a : L} (b : ArtinNativeBank X o a) (u : DevelopedEdge X o a)
    (same : u.physicalWall=b.representative.physicalWall) : u.nativeBank b.2=b := by
  have q : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk b.representative.initial.val :=
    eq_of_heq (Sigma.mk.inj_iff.mp same).2
  exact Prod.ext (Subtype.ext (q.trans b.representative_coset)) rfl

include ir in
theorem occupied_bank_support_iff (b : OccupiedArtinBank X o) (x : sites X o) :
    x∈occupiedBankSupport b ↔
      x∈artinBankHalfspace b.2 ∧ ∃ y,(metric X o).d x y=1 ∧ y∉artinBankHalfspace b.2 := by
  constructor
  · intro inside
    obtain ⟨u,wall,atX⟩ := developed_edge_at_turn_bank b.2.representative x b.2.2 inside
    have bank := bank_at_edge_on_same_wall ir b.2 u wall
    have near : (metric X o).d u.initial u.terminal=1 := by
      rw [developed_artin_metric_is_separator_count ir,
        developed_artin_edge_crosses_its_wall (⟨b.1,u⟩ : ArtinDevelopedEdge X o),Set.ncard_singleton]
    change u.bankEndpoint b.2.2=x at atX
    rw [←bank,←atX]
    refine ⟨(u.bank_halfspace_eq_closer ir _ _).mpr ?_,u.bankEndpoint (!b.2.2),?_,?_⟩
    · cases b.2.2 <;> simp [DevelopedEdge.bankEndpoint,(metric X o).refl,
        (metric X o).symm u.terminal u.initial,near]
    · cases b.2.2 <;> simpa [DevelopedEdge.bankEndpoint,
        (metric X o).symm u.terminal u.initial] using near
    · rw [u.bank_halfspace_eq_closer ir]
      cases b.2.2 <;> simp [DevelopedEdge.bankEndpoint,(metric X o).refl]
  · rintro ⟨left,y,one,right⟩
    let w := b.2.representative.physicalWall
    have apart : developedArtinSign w x≠developedArtinSign w y := by
      intro eq
      apply right
      change developedArtinSign w y=developedArtinSign w (b.2.representative.bankEndpoint b.2.2)
      exact eq.symm.trans left
    obtain ⟨a,d,⟨atX,atY⟩|⟨atY,atX⟩⟩ := developed_metric_unit_is_native_edge one
    all_goals
      have same : w=d.physicalWall := by
        have h : w∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal := by
          change developedArtinSign w d.initial≠developedArtinSign w d.terminal
          rw [atX,atY]
          first | exact apart | exact apart.symm
        rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)] at h
        exact Set.mem_singleton_iff.mp h
    · let u : OccupiedArtinBank X o := ⟨a,d.nativeBank true⟩
      have side : artinBankHalfspace b.2=artinBankHalfspace u.2 := by
        ext z
        change (developedArtinSign w z=developedArtinSign w (b.2.representative.bankEndpoint b.2.2)) ↔ _
        rw [show u.2=d.nativeBank true from rfl,d.bank_halfspace_reads ir,←same]
        rw [show d.bankEndpoint true=x from atX]
        exact ⟨fun h=>h.trans left.symm,fun h=>h.trans left⟩
      have eq := occupied_artin_bank_halfspace_injective ir side
      rw [eq]
      exact atX ▸ d.endpoint_on_own_bank true
    · let u : OccupiedArtinBank X o := ⟨a,d.nativeBank false⟩
      have side : artinBankHalfspace b.2=artinBankHalfspace u.2 := by
        ext z
        change (developedArtinSign w z=developedArtinSign w (b.2.representative.bankEndpoint b.2.2)) ↔ _
        rw [show u.2=d.nativeBank false from rfl,d.bank_halfspace_reads ir,←same]
        rw [show d.bankEndpoint false=x from atX]
        exact ⟨fun h=>h.trans left.symm,fun h=>h.trans left⟩
      have eq := occupied_artin_bank_halfspace_injective ir side
      rw [eq]
      exact atX ▸ d.endpoint_on_own_bank false

variable {G : Type} [Group G] [MulAction G (sites X o)]
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)

theorem occupied_bank_support_natural (g : G) (b : OccupiedArtinBank X o) :
    letI := occupiedArtinBankAction ir iso
    occupiedBankSupport (g • b)=g • occupiedBankSupport b := by
  letI := occupiedArtinBankAction ir iso
  have side (x : sites X o) : g • x∈artinBankHalfspace (g • b).2 ↔ x∈artinBankHalfspace b.2 := by
    rw [occupied_bank_halfspace_natural ir iso]
    exact Set.smul_mem_smul_set_iff
  ext u
  obtain ⟨x,rfl⟩ := (MulAction.toPerm g).surjective u
  change g • x∈occupiedBankSupport (g • b) ↔ g • x∈g • occupiedBankSupport b
  rw [Set.smul_mem_smul_set_iff,occupied_bank_support_iff ir,occupied_bank_support_iff ir,side]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,dist,out⟩
    obtain ⟨y,rfl⟩ := (MulAction.toPerm g).surjective v
    change (metric X o).d (g • x) (g • y)=1 at dist
    exact ⟨y,(iso g x y).symm.trans dist,fun h=>out ((side y).mpr h)⟩
  · rintro ⟨y,dist,out⟩
    exact ⟨g • y,(iso g x y).trans dist,fun h=>out ((side y).mp h)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.occupied_bank_support_natural
