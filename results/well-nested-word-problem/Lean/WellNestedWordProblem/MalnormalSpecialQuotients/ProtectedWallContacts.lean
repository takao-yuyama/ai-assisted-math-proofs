import WellNestedWordProblem.MalnormalSpecialQuotients.SaturatedWallFiberSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.WallCarrierAction
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentWallBankRepresentatives

/-! Wall contacts remain separable after saturation by the boundary
group retained by the refinement. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V I : Type} {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTProtectedWallContacts : MulAction (loops X o) (sites X o) := Development.deck X o

def protectedWallContacts (P : Subgroup (loops X o)) (w : PhysicalWall E) (A : Set (sites X o)) :
    Set (loops X o) :=
  (P : Set (loops X o))*wallTranslations (wallCuts (X := X) (o := o)) w A

theorem mem_protectedWallContacts_iff (P : Subgroup (loops X o)) (w : PhysicalWall E)
    (A : Set (sites X o)) (g : loops X o) :
    g∈protectedWallContacts X o P w A ↔
      ∃ p∈P, wallCuts (p • w) (g • A) := by
  constructor
  · intro h
    obtain ⟨p,hp,z,hz,rfl⟩ := Set.mem_mul.mp h
    refine ⟨p,hp,?_⟩
    rw [mul_smul]
    exact (wall_cuts_deck_translate X o p w (z • A)).mpr hz
  · rintro ⟨p,hp,hit⟩
    refine Set.mem_mul.mpr ⟨p,hp,p⁻¹*g,?_,mul_inv_cancel_left ..⟩
    have h : p • ((p⁻¹*g) • A)=g • A := by rw [←mul_smul,mul_inv_cancel_left]
    rw [←h] at hit
    exact (wall_cuts_deck_translate X o p w ((p⁻¹*g) • A)).mp hit

theorem finite_refinement_for_protected_wall_contacts [Fintype L] [Finite V] [Finite I]
    (D : FiniteIndexNormalSubgroup (loops X o)) (A : Set (sites X o))
    (cvA : Convex (metric X o) A) (ir : ∀ a, ¬E a a)
    (b : sites X o) (R : ℕ)
    (near : ∀ x∈A, ∃ h∈MulAction.stabilizer (loops X o) A, (metric X o).d x (h • b)≤R)
    (P : Subgroup (loops X o)) (w : I→PhysicalWall E)
    (sep : ∀ i j (x y z : loops X o), SubsetSeparable
      (((MulAction.stabilizer (loops X o) (w i)⊓D.toSubgroup).map (MulAut.conj x).toMonoidHom :
        Set (loops X o))*(((P⊓D.toSubgroup : Subgroup (loops X o)) : Set (loops X o))*
        (((MulAction.stabilizer (loops X o) (w j)⊓D.toSubgroup).map (MulAut.conj y).toMonoidHom :
          Set (loops X o))*
        ((MulAction.stabilizer (loops X o) A⊓D.toSubgroup).map (MulAut.conj z).toMonoidHom :
          Set (loops X o)))))) :
    ∃ N : FiniteIndexNormalSubgroup (loops X o), N.toSubgroup≤D.toSubgroup ∧
      let S (i : I) (c : loops X o⧸D.toSubgroup) := protectedWallContacts X o P (w i) A ∩
        {g | (QuotientGroup.mk' D.toSubgroup) g=c}
      ∀ i j c, Disjoint (S i c) (S j c) → ImagesDisjoint N (S i c) (S j c) := by
  choose T finiteT t rows using fun i => finite_wall_contact_double_cosets X o A cvA ir b R near (w i)
  let _ : ∀ i, Finite (T i) := finiteT
  let Q := MulAction.stabilizer (loops X o) A
  let F (i : I) := MulAction.stabilizer (loops X o) (w i)
  have read (i : I) : protectedWallContacts X o P (w i) A=⋃ j, saturatedDoubleCoset P (F i) Q (t i j) := by
    change (P : Set (loops X o))*wallTranslations (wallCuts (X := X) (o := o)) (w i) A=_
    rw [rows i]
    ext h
    constructor
    · intro hit
      obtain ⟨p,hp,y,hy,rfl⟩ := Set.mem_mul.mp hit
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_mul.mpr ⟨p,hp,y,hj,rfl⟩⟩
    · intro hit
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hit
      obtain ⟨p,hp,y,hy,rfl⟩ := Set.mem_mul.mp hj
      exact Set.mem_mul.mpr ⟨p,hp,y,Set.mem_iUnion.mpr ⟨j,hy⟩,rfl⟩
  obtain ⟨N,below,good⟩ := finite_refinement_preserves_saturated_fiber_intersections D P Q F T t sep
  refine ⟨N,below,?_⟩
  dsimp only
  intro i j c
  rw [read i,read j]
  exact good i j c

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_refinement_for_protected_wall_contacts
