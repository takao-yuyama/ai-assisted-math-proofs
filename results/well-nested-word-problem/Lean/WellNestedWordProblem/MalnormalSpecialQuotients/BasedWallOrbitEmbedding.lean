import WellNestedWordProblem.MalnormalSpecialQuotients.CompactBasedWallAuxiliaries

/-! The same contact synchronism used for the auxiliary family
also identifies the exact wall orbits of the preferred boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V I : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTBasedWallOrbitEmbedding : MulAction (loops X o) (sites X o) := Development.deck X o

theorem preferred_wall_orbits_for_edge_near_boundary
    (A : Set (sites X o)) (N : Subgroup (loops X o)) (R : ℕ)
    (J : Subgroup (Artin E)) [J.FiniteIndex]
    (below : J.comap (loops X o).subtype≤N)
    (keeps : MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype)
    (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
    (models : ∀ i, BasedWallAuxiliary X o A (d i) N R)
    (rep : ∀ (a : L) (u : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
      ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧
        k • (d i).physicalWall=u.physicalWall)
    {a : L} (u v : DevelopedEdge X o a)
    (u₀ : u.initial∈A) (u₁ : u.terminal∈A) (v₀ : v.initial∈Superconvex.neighborhood (metric X o) A (2*R+1))
    (same : u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J)) :
    ∃ g : loops X o, g∈MulAction.stabilizer (loops X o) A⊓J.comap (loops X o).subtype ∧
      g • u.physicalWall=v.physicalWall := by
  let P := MulAction.stabilizer (loops X o) A
  let K := J.comap (loops X o).subtype
  obtain ⟨i,k,hk,ku⟩ := rep a u u₀ u₁
  have eq : label i=a := congrArg Sigma.fst ku
  subst a
  have left := (coset_wall_eq_iff_deck_translate J (d i) u).mpr ⟨k,keeps hk,ku⟩
  obtain ⟨h,hh,hv⟩ := (coset_wall_eq_iff_deck_translate J (d i) v).mp (left.trans same)
  have contact := wall_bank_contact_of_deck_wall_match X o (d i) v h hv
  have near : (Superconvex.neighborhood (metric X o) A (2*R+1)∩h • (d i).wallBank).Nonempty :=
    ⟨v.initial,v₀,contact⟩
  obtain ⟨p,hp,q,hq,read⟩ := Set.mem_mul.mp ((models i).wall_contacts h (below hh) near)
  have atD : q • (d i).initial∈(d i).wallBank := by
    rw [←show q • (d i).wallBank=(d i).wallBank from hq.1]
    exact Set.smul_mem_smul_set (show (d i).initial∈(d i).wallBank from rfl)
  have qFix : q • (d i).physicalWall=(d i).physicalWall :=
    (single_origin_controls_wall_bank X o (label i) (QuotientGroup.mk (d i).initial.val)
      q (d i).initial rfl).mp atD
  have pv : p • (d i).physicalWall=v.physicalWall := calc
    _ = p • (q • (d i).physicalWall) := congrArg (p • ·) qFix.symm
    _ = (p*q) • (d i).physicalWall := (mul_smul p q (d i).physicalWall).symm
    _ = _ := read.symm ▸ hv
  refine ⟨p*k⁻¹,⟨P.mul_mem hp.1 (P.inv_mem hk.1),K.mul_mem (keeps hp) (K.inv_mem (keeps hk))⟩,?_⟩
  calc
    _ = p • (k⁻¹ • u.physicalWall) := mul_smul p k⁻¹ u.physicalWall
    _ = p • (k⁻¹ • (k • (d i).physicalWall)) := congrArg (fun w : PhysicalWall E => p • (k⁻¹ • w)) ku.symm
    _ = p • (d i).physicalWall := congrArg (p • ·) (inv_smul_smul k _)
    _ = _ := pv
theorem preferred_wall_orbits_agree_with_ambient
    (A : Set (sites X o)) (N : Subgroup (loops X o)) (R : ℕ)
    (J : Subgroup (Artin E)) [J.FiniteIndex]
    (below : J.comap (loops X o).subtype≤N)
    (keeps : MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype)
    (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
    (models : ∀ i, BasedWallAuxiliary X o A (d i) N R)
    (rep : ∀ (a : L) (u : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
      ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧
        k • (d i).physicalWall=u.physicalWall)
    {a : L} (u v : DevelopedEdge X o a)
    (u₀ : u.initial∈A) (u₁ : u.terminal∈A) (v₀ : v.initial∈A)
    (same : u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J)) :
    ∃ g : loops X o, g∈MulAction.stabilizer (loops X o) A⊓J.comap (loops X o).subtype ∧
      g • u.physicalWall=v.physicalWall := by
  exact preferred_wall_orbits_for_edge_near_boundary X o A N R J below keeps label d models rep
    u v u₀ u₁ ⟨v.initial,v₀,((metric X o).refl _).le.trans (Nat.zero_le _)⟩ same

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_wall_orbits_agree_with_ambient
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_wall_orbits_for_edge_near_boundary
