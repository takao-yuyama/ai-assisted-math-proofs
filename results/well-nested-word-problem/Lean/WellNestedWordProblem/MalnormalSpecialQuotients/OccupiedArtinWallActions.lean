import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity
import WellNestedWordProblem.MalnormalSpecialQuotients.WallHalfspacesFromDistances

/-! An occupied Artin bank is determined by its oriented
halfspace. Isometries of the development therefore transport
the banks even when they reverse a native label. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section

variable {L V : Type} {E : L→L→Prop} {X : Local E V} {o : V} [Finite V] [Fintype L]
variable (ir : ∀ a,¬E a a)

abbrev OccupiedArtinBank (X : Local E V) (o : V) := Σ a,ArtinNativeBank X o a

def artinBankHalfspace {a : L} (b : ArtinNativeBank X o a) : Set (Development.sites X o) :=
  {x | developedArtinSign b.representative.physicalWall x=
    developedArtinSign b.representative.physicalWall (b.representative.bankEndpoint b.2)}

include ir in
private theorem edge_unit_distance {a : L} (d : DevelopedEdge X o a) :
    (metric X o).d d.initial d.terminal=1 := by
  rw [developed_artin_metric_is_separator_count ir,
    developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o),Set.ncard_singleton]

include ir in
private theorem reverse_wall_side_is_closer {a : L} (d : DevelopedEdge X o a) (x : sites X o) :
    developedArtinSign d.physicalWall x=developedArtinSign d.physicalWall d.terminal ↔
      (metric X o).d x d.terminal<(metric X o).d x d.initial := by
  apply closer_to_same_side_at_wall_edge developedArtinSign
    (fun u v=>finitely_many_native_artin_separators u.val v.val) (developed_artin_metric_is_separator_count ir)
  rw [←developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)]
  ext w
  exact ne_comm

omit [Finite V] [Fintype L] in
include ir in
theorem DevelopedEdge.bank_halfspace_reads {a : L} (d : DevelopedEdge X o a) (s : Bool)
    (x : sites X o) :
    x∈(artinBankHalfspace (d.nativeBank s)) ↔
      developedArtinSign d.physicalWall x=developedArtinSign d.physicalWall (d.bankEndpoint s) := by
  let b := d.nativeBank s
  let u := b.representative.bankEndpoint s
  have bank : u∈b.representative.turnBank s := by
    rw [←b.representative.native_bank_sites]
    exact b.representative.endpoint_on_own_bank s
  have inD : u∈d.turnBank s := by
    have actual : b.representative.turnBank s=d.turnBank s := d.native_bank_sites s
    exact actual ▸ bank
  have same : (QuotientGroup.mk u.val : Index E a)=QuotientGroup.mk (d.bankEndpoint s).val := by
    cases s <;> exact inD
  have compare : developedArtinSign d.physicalWall u=developedArtinSign d.physicalWall (d.bankEndpoint s) :=
    physical_side_constant_on_link_coset E a d.physicalWall.2 (ir a) same
  change (developedArtinSign b.representative.physicalWall x=developedArtinSign b.representative.physicalWall u) ↔ _
  rw [d.bank_representative_physical s,compare]

include ir in
theorem DevelopedEdge.bank_halfspace_eq_closer {a : L} (d : DevelopedEdge X o a) (s : Bool)
    (x : sites X o) :
    x∈(artinBankHalfspace (d.nativeBank s)) ↔
      (metric X o).d x (d.bankEndpoint s)<(metric X o).d x (d.bankEndpoint (!s)) := by
  rw [d.bank_halfspace_reads ir]
  cases s
  · exact reverse_wall_side_is_closer ir d x
  · exact developed_artin_wall_side_is_closer_side ir (⟨a,d⟩ : ArtinDevelopedEdge X o) x

omit [Finite V] [Fintype L] in
private theorem every_bank_has_edge (b : OccupiedArtinBank X o) :
    ∃ d : DevelopedEdge X o b.1,d.nativeBank b.2.2=b.2 := by
  exact ⟨b.2.representative,Prod.ext (Subtype.ext b.2.representative_coset) rfl⟩

include ir in
theorem occupied_artin_bank_halfspace_injective :
    Function.Injective (fun b : OccupiedArtinBank X o=>(artinBankHalfspace b.2)) := by
  intro u v eq
  obtain ⟨d,hd⟩ := every_bank_has_edge u
  obtain ⟨e,he⟩ := every_bank_has_edge v
  have wCut : developedArtinSign d.physicalWall d.initial≠developedArtinSign d.physicalWall d.terminal := by
    change d.physicalWall∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal
    rw [developed_artin_edge_crosses_its_wall (⟨u.1,d⟩ : ArtinDevelopedEdge X o)]
    exact Set.mem_singleton _
  have same_wall : e.physicalWall=d.physicalWall := by
    have different : developedArtinSign e.physicalWall d.initial≠developedArtinSign e.physicalWall d.terminal := by
      intro same
      have test (x : sites X o) : x∈(artinBankHalfspace u.2) ↔ x∈(artinBankHalfspace v.2) := Set.ext_iff.mp eq x
      have read (x : sites X o) :
          (developedArtinSign d.physicalWall x=developedArtinSign d.physicalWall (d.bankEndpoint u.2.2)) ↔
          (developedArtinSign e.physicalWall x=developedArtinSign e.physicalWall (e.bankEndpoint v.2.2)) := by
        have h := test x
        rw [←hd,←he,d.bank_halfspace_reads ir,e.bank_halfspace_reads ir] at h
        exact h
      have tail := (read d.terminal).symm
      rw [←same] at tail
      have compare := (read d.initial).trans tail
      have sameBool : ∀ a b c : Bool,(a=c ↔ b=c) → a=b := by decide
      exact wCut (sameBool _ _ _ compare)
    change e.physicalWall∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal at different
    rw [developed_artin_edge_crosses_its_wall (⟨u.1,d⟩ : ArtinDevelopedEdge X o)] at different
    exact Set.mem_singleton_iff.mp different
  have readD : d.physicalWall=(⟨u.1,u.2.1.val⟩ : PhysicalWall E) :=
    congrArg (fun t : ArtinNativeBank X o u.1=>Sigma.mk u.1 t.1.val) hd
  have readE : e.physicalWall=(⟨v.1,v.2.1.val⟩ : PhysicalWall E) :=
    congrArg (fun t : ArtinNativeBank X o v.1=>Sigma.mk v.1 t.1.val) he
  have reads := readE.symm.trans (same_wall.trans readD)
  obtain ⟨a,U⟩ := u
  obtain ⟨b,B⟩ := v
  have label : b=a := (Sigma.mk.inj_iff.mp reads).1
  subst b
  have first : U.1=B.1 := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp reads).2).symm
  have second : U.2=B.2 := by
    change d.nativeBank U.2=U at hd
    have pos (s : Bool) : (d.nativeBank s).1=U.1 := by
      have value : (d.nativeBank U.2).1=U.1 := congrArg Prod.fst hd
      exact value
    have other : d.nativeBank B.2=B := Prod.ext ((pos B.2).trans first) rfl
    have test := Set.ext_iff.mp eq d.initial
    change d.initial∈(artinBankHalfspace U) ↔ d.initial∈(artinBankHalfspace B) at test
    rw [←hd,←other,d.bank_halfspace_eq_closer ir,d.bank_halfspace_eq_closer ir] at test
    have near := edge_unit_distance ir d
    generalize U.2=s at test ⊢
    generalize B.2=t at test ⊢
    cases s <;> cases t <;> try rfl
    all_goals simp [DevelopedEdge.bankEndpoint,(metric X o).refl,near] at test
  exact congrArg (Sigma.mk a) (Prod.ext first second)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.occupied_artin_bank_halfspace_injective
