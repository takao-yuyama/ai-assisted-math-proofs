import WellNestedWordProblem.MalnormalSpecialQuotients.MetricArtinBankSupports
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteMetricOrbitBanks

/-! Ordered unit segments display occupied banks equivariantly.
Their finite orbit bank gives one for the banks and for each
individual bank support under its stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {G L V : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Fintype L] [Finite V] [MulAction G (sites X o)]
variable (ir : ∀ a,¬E a a)
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)

abbrev ArtinUnitPairs (X : Local E V) (o : V) :=
  {p : sites X o×sites X o // (metric X o).d p.1 p.2=1}

@[instance_reducible] def artinUnitPairAction : MulAction G (ArtinUnitPairs X o) where
  smul g p := ⟨(g • p.val.1,g • p.val.2),(iso g _ _).trans p.property⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h _) (mul_smul g h _))

include ir in
private theorem unit_pair_displays_occupied_bank (p : ArtinUnitPairs X o) :
    ∃ b : OccupiedArtinBank X o,artinBankHalfspace b.2=
      {z | (metric X o).d z p.val.1<(metric X o).d z p.val.2} := by
  obtain ⟨a,d,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := developed_metric_unit_is_native_edge p.property
  · refine ⟨⟨a,d.nativeBank true⟩,Set.ext fun z=>?_⟩
    change z∈artinBankHalfspace (d.nativeBank true) ↔ _
    rw [d.bank_halfspace_eq_closer ir]
    change (metric X o).d z d.initial<(metric X o).d z d.terminal ↔ _
    rw [h₁,h₂]
    rfl
  · refine ⟨⟨a,d.nativeBank false⟩,Set.ext fun z=>?_⟩
    change z∈artinBankHalfspace (d.nativeBank false) ↔ _
    rw [d.bank_halfspace_eq_closer ir]
    change (metric X o).d z d.terminal<(metric X o).d z d.initial ↔ _
    rw [h₁,h₂]
    rfl

def artinUnitPairBank (p : ArtinUnitPairs X o) : OccupiedArtinBank X o :=
  (unit_pair_displays_occupied_bank ir p).choose

theorem artin_unit_pair_bank_reads (p : ArtinUnitPairs X o) (x : sites X o) :
    x∈artinBankHalfspace (artinUnitPairBank ir p).2 ↔
      (metric X o).d x p.val.1<(metric X o).d x p.val.2 :=
  (unit_pair_displays_occupied_bank ir p).choose_spec ▸ Iff.rfl

theorem artin_unit_pair_bank_moves (g : G) (p : ArtinUnitPairs X o) :
    letI := artinUnitPairAction iso
    letI := occupiedArtinBankAction ir iso
    artinUnitPairBank ir (g • p)=g • artinUnitPairBank ir p := by
  let _ := artinUnitPairAction iso
  let _ := occupiedArtinBankAction ir iso
  apply occupied_artin_bank_halfspace_injective ir
  change artinBankHalfspace (artinUnitPairBank ir (g • p)).2=
    artinBankHalfspace (g • artinUnitPairBank ir p).2
  rw [occupied_bank_halfspace_natural ir iso]
  ext x
  obtain ⟨z,rfl⟩ := (MulAction.toPerm g).surjective x
  change g • z∈artinBankHalfspace (artinUnitPairBank ir (g • p)).2 ↔
    g • z∈g • artinBankHalfspace (artinUnitPairBank ir p).2
  rw [Set.smul_mem_smul_set_iff,artin_unit_pair_bank_reads,artin_unit_pair_bank_reads]
  change (metric X o).d (g • z) (g • p.val.1)<(metric X o).d (g • z) (g • p.val.2) ↔ _
  rw [iso,iso]

include ir in
theorem artin_pair_origin_at_bank (b : OccupiedArtinBank X o) (x : sites X o) :
    x∈occupiedBankSupport b ↔ ∃ p : ArtinUnitPairs X o,artinUnitPairBank ir p=b ∧ p.val.1=x := by
  constructor
  · intro inside
    obtain ⟨d,same,read⟩ := developed_edge_at_turn_bank b.2.representative x b.2.2 inside
    have atBank : d.nativeBank b.2.2=b.2 := by
      have q : (QuotientGroup.mk d.initial.val : Index E b.1)=QuotientGroup.mk b.2.representative.initial.val :=
        eq_of_heq (Sigma.mk.inj_iff.mp same).2
      exact Prod.ext (Subtype.ext (q.trans b.2.representative_coset)) rfl
    have unit : (metric X o).d d.initial d.terminal=1 := by
      rw [developed_artin_metric_is_separator_count ir,
        developed_artin_edge_crosses_its_wall (⟨b.1,d⟩ : ArtinDevelopedEdge X o),Set.ncard_singleton]
    let s := b.2.2
    have len : (metric X o).d (d.bankEndpoint s) (d.bankEndpoint (!s))=1 := by
      cases s <;> simpa [DevelopedEdge.bankEndpoint,(metric X o).symm d.terminal d.initial] using unit
    let p : ArtinUnitPairs X o := ⟨(d.bankEndpoint s,d.bankEndpoint (!s)),len⟩
    refine ⟨p,?_ ,read⟩
    apply occupied_artin_bank_halfspace_injective ir
    change artinBankHalfspace (artinUnitPairBank ir p).2=artinBankHalfspace b.2
    rw [←atBank]
    ext z
    rw [artin_unit_pair_bank_reads,d.bank_halfspace_eq_closer ir]
  · rintro ⟨p,rfl,rfl⟩
    apply (occupied_bank_support_iff ir _ _).mpr
    refine ⟨(artin_unit_pair_bank_reads ir p _).mpr (by rw [(metric X o).refl,p.property]; exact Nat.zero_lt_one),
      p.val.2,p.property,?_⟩
    intro here
    have bad := (artin_unit_pair_bank_reads ir p _).mp here
    rw [(metric X o).refl] at bad
    exact Nat.not_lt_zero _ bad

theorem occupied_artin_banks_have_finite_orbit_banks [Finite (Orbit G (sites X o))]
    (balls : ∀ x : sites X o,{y | (metric X o).d x y≤1}.Finite) :
    letI := occupiedArtinBankAction ir iso
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (OccupiedArtinBank X o)) ∧
      ∀ b : OccupiedArtinBank X o,
        HasOrbitBank (MulAction.stabilizer G b) (occupiedBankSupport b) := by
  let _ := occupiedArtinBankAction ir iso
  let _ := artinUnitPairAction iso
  let f (p : ArtinUnitPairs X o) := p.val.1
  have moves (g : G) (p : ArtinUnitPairs X o) : f (g • p)=g • f p := rfl
  have finite (x : sites X o) : Finite {p : ArtinUnitPairs X o // f p=x} := by
    let B := {y : sites X o // (metric X o).d x y≤1}
    let _ : Finite B := balls x
    apply Finite.of_injective (fun p=> (⟨p.val.val.2,by
      have eq : p.val.val.1=x := p.property
      exact ((congrArg (fun a=>(metric X o).d a p.val.val.2) eq).symm.trans p.val.property).le⟩ : B))
    intro p q same
    exact Subtype.ext (Subtype.ext (Prod.ext (p.property.trans q.property.symm) (congrArg Subtype.val same)))
  let _ : Finite (Orbit G (ArtinUnitPairs X o)) := Canonical.finite_orbits_of_equivariant_finite_fibers (G:=G) f moves finite
  have source := orbit_bank_of_finite_orbits (G:=G) (U:=ArtinUnitPairs X o)
  have hit : Function.Surjective (artinUnitPairBank (X:=X) (o:=o) ir) := by
    intro b
    have onBank := b.2.representative.endpoint_on_own_bank b.2.2
    have eq : b.2.representative.nativeBank b.2.2=b.2 :=
      Prod.ext (Subtype.ext b.2.representative_coset) rfl
    rw [eq] at onBank
    obtain ⟨p,label,_⟩ := (artin_pair_origin_at_bank ir b (b.2.representative.bankEndpoint b.2.2)).mp onBank
    exact ⟨p,label⟩
  have all := equivariant_image_orbit_bank (G:=G) source (artinUnitPairBank ir) (artin_unit_pair_bank_moves ir iso)
  rw [Set.image_univ,Set.range_eq_univ.mpr hit] at all
  refine ⟨all,fun b=>?_⟩
  have fibre := equivariant_fiber_orbit_bank (G:=G) source (artinUnitPairBank ir) (artin_unit_pair_bank_moves ir iso) b
  have bank := equivariant_image_orbit_bank (G:=G) fibre f moves
  have shape : f '' {p | artinUnitPairBank ir p=b}=occupiedBankSupport b := by
    ext x
    exact (artin_pair_origin_at_bank ir b x).symm
  rwa [shape] at bank

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.occupied_artin_banks_have_finite_orbit_banks
