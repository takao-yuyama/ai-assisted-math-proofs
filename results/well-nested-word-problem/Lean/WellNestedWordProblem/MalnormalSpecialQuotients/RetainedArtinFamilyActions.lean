import WellNestedWordProblem.MalnormalSpecialQuotients.RetainedPhysicalBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnBankRecognition

/-! Retaining a physical wall means retaining both its
occupied banks. Equivariance of the cooriented edge reads
therefore gives equivariance of the active wall predicate. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I]
variable {K : I→Type}
variable (ir : ∀ a,¬E a a)
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)
variable (C : I→Set (sites X o)) (cv : ∀ i,Convex (metric X o) (C i))
variable (p : ∀ i,K i↪PhysicalWall E) (side : ∀ i,K i→sites X o→Bool)
variable (reads : ∀ i k (x y : sites X o),side i k x≠side i k y ↔
  developedArtinSign (p i k) x≠developedArtinSign (p i k) y)
variable (visible : ∀ i k,∃ x∈C i,∃ y∈C i,side i k x≠side i k y)
variable (move : ∀ (g : G) (i : I),K i→K (g • i))
variable (natural : ∀ (g : G) (i : I) (k : K i) x,side (g • i) (move g i k) (g • x)=side i k x)

local notation "Bank" => (OccupiedArtinBank X o)
local notation "BAct" => (occupiedArtinBankAction ir iso)
local notation "BMove" => (moveOccupiedArtinBank ir iso)

private def retained (i : I) (k : K i×Bool) : Bank :=
  retainedOccupiedBank (p i) (side i) (reads i) (C i) (cv i) (visible i) k

private theorem all_orientations_are_retained (i : I) (b : Bank) :
    (occupiedBankCoordinates b).1∈Set.range (p i) ↔
      b∈Set.range (retained C cv p side reads visible i) := by
  constructor
  · rintro ⟨k,eq⟩
    let order := retainedBankOrder (p i) (side i) (reads i) (C i) (cv i) (visible i) k
    refine ⟨(k,order.symm (occupiedBankCoordinates b).2),?_⟩
    apply occupiedBankCoordinates.injective
    rw [retained,retained_occupied_bank_coordinates]
    exact Prod.ext eq (order.apply_symm_apply _)
  · rintro ⟨k,rfl⟩
    rw [retained,retained_occupied_bank_coordinates]
    exact ⟨k.1,rfl⟩

include natural in
private theorem moved_retention (g : G) (i : I) (k : K i) (b : Bool) :
    retained C cv p side reads visible (g • i) (move g i k,b)=
      BMove g (retained C cv p side reads visible i (k,b)) := by
  let _ := BAct
  apply occupied_artin_bank_halfspace_injective ir
  change artinBankHalfspace (retained C cv p side reads visible (g • i) (move g i k,b)).2=
    artinBankHalfspace (BMove g (retained C cv p side reads visible i (k,b))).2
  change _=artinBankHalfspace (g • retained C cv p side reads visible i (k,b)).2
  rw [occupied_bank_halfspace_natural ir iso,retained,retained,retained_occupied_bank_halfspace ir,
    retained_occupied_bank_halfspace ir]
  ext y
  obtain ⟨x,rfl⟩ := (MulAction.toPerm g).surjective y
  change g • x ∈ {y | side (g • i) (move g i k) y=b} ↔
    g • x ∈ g • {y | side i k y=b}
  rw [Set.smul_mem_smul_set_iff]
  change side (g • i) (move g i k) (g • x)=b ↔ side i k x=b
  rw [natural]

def relativeArtinActive (a : L) (i : I) (q : Index E a) : Prop :=
  (⟨a,q⟩ : PhysicalWall E)∉Set.range (p i)

include C cv reads visible move natural in
theorem relative_artin_active_is_equivariant (g : G) (i : I) (b : Bank) :
    occupiedBankActive (relativeArtinActive p) (g • i) (BMove g b) ↔
      occupiedBankActive (relativeArtinActive p) i b := by
  let _ := BAct
  have forward (h : G) (j : I) (u : Bank)
      (atJ : u∈Set.range (retained C cv p side reads visible j)) :
      h • u∈Set.range (retained C cv p side reads visible (h • j)) := by
    obtain ⟨⟨k,s⟩,rfl⟩ := atJ
    exact ⟨(move h j k,s),moved_retention ir iso C cv p side reads visible move natural h j k s⟩
  have both : (g • b)∈Set.range (retained C cv p side reads visible (g • i)) ↔
      b∈Set.range (retained C cv p side reads visible i) := by
    refine ⟨fun h=>?_,forward g i b⟩
    have back := forward g⁻¹ (g • i) (g • b) h
    have onI : g⁻¹ • (g • i) = i := inv_smul_smul g i
    have onB : g⁻¹ • (g • b) = b := inv_smul_smul g b
    rwa [onI, onB] at back
  change (occupiedBankCoordinates (g • b)).1∉Set.range (p (g • i)) ↔
    (occupiedBankCoordinates b).1∉Set.range (p i)
  rw [all_orientations_are_retained C cv p side reads visible,all_orientations_are_retained C cv p side reads visible,both]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.relative_artin_active_is_equivariant
