import WellNestedWordProblem.MalnormalSpecialQuotients.MetricArtinBankSupports
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedWallLinearSeparation

/-! Only occupied physical walls contribute to class parity.
On these banks an isometry may reverse the sign convention,
but preserves the exact set of separating banks. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Classical
noncomputable section

variable {L V : Type} {E : L→L→Prop} {X : Local E V} {o : V} [Finite V] [Fintype L]
variable (ir : ∀ a,¬E a a)

def occupiedBankCoordinates : OccupiedArtinBank X o ↪ PhysicalWall E×Bool where
  toFun b := (⟨b.1,b.2.1.val⟩,b.2.2)
  inj' := by
    rintro ⟨a,p⟩ ⟨b,q⟩ eq
    have l : a=b := congrArg (fun k : PhysicalWall E×Bool=>k.1.1) eq
    subst b
    have first : p.1=q.1 := Subtype.ext (eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Prod.fst eq)).2))
    exact congrArg (Sigma.mk a) (Prod.ext first (congrArg (fun k : PhysicalWall E×Bool=>k.2) eq))

def occupiedBankSign (b : OccupiedArtinBank X o) (x : sites X o) : Bool :=
  decide (x∈artinBankHalfspace b.2)

theorem occupied_bank_difference (b : OccupiedArtinBank X o) (x y : sites X o) :
    occupiedBankSign b x≠occupiedBankSign b y ↔
      developedBankSign (occupiedBankCoordinates b) x≠developedBankSign (occupiedBankCoordinates b) y := by
  have wall : b.2.representative.physicalWall=(occupiedBankCoordinates b).1 :=
    congrArg (Sigma.mk b.1) b.2.representative_coset
  have truth : ∀ a b c : Bool,decide (a=c)≠decide (b=c) ↔ a≠b := by decide
  have reads (z : sites X o) : occupiedBankSign b z =
      decide (developedArtinSign b.2.representative.physicalWall z=
        developedArtinSign b.2.representative.physicalWall (b.2.representative.bankEndpoint b.2.2)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [occupiedBankSign,decide_eq_true_eq]
    rfl
  rw [reads x,reads y,truth,wall]
  rfl

include ir in
theorem separating_coordinates_occupied {x y : sites X o} {z : PhysicalWall E×Bool}
    (apart : z∈physicalSeparators (developedBankSign (X:=X) (o:=o)) x y) :
    z∈Set.range (occupiedBankCoordinates (X:=X) (o:=o)) := by
  obtain ⟨p,first,last,_⟩ := geodesic X o x y
  have cut : developedArtinSign z.1 (p.v 0)≠developedArtinSign z.1 (p.v p.n) := by
    change developedArtinSign z.1 p.first≠developedArtinSign z.1 p.last
    rwa [first,last]
  obtain ⟨_,a,d,_,_,isWall,_,_⟩ := developed_artin_unique_cut_in_window ir z.1 p
    (Nat.zero_le _) le_rfl cut
  exact ⟨⟨a,d.nativeBank z.2⟩,Prod.ext isWall.symm rfl⟩

include ir in
theorem class_parity_uses_occupied_banks {J : Type} (classify : PhysicalWall E×Bool→J)
    (j : J) (x y : sites X o) :
    classParity classify developedBankSign j x y=
      classParity (classify ∘ occupiedBankCoordinates) occupiedBankSign j x y := by
  let A := classSeparator classify (developedBankSign (X:=X) (o:=o)) j x y
  let B := classSeparator (classify ∘ occupiedBankCoordinates) occupiedBankSign j x y
  have images : occupiedBankCoordinates '' B=A := by
    ext w
    constructor
    · rintro ⟨b,⟨read,hit⟩,rfl⟩
      exact ⟨read,(occupied_bank_difference b x y).mp hit⟩
    · rintro ⟨read,hit⟩
      obtain ⟨b,rfl⟩ := separating_coordinates_occupied ir hit
      exact ⟨b,⟨read,(occupied_bank_difference b x y).mpr hit⟩,rfl⟩
  have cards := Set.ncard_image_of_injective B occupiedBankCoordinates.injective
  rw [images] at cards
  unfold classParity
  exact congrArg (fun n : ℕ=>(n : ZMod 2)) cards

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.class_parity_uses_occupied_banks
