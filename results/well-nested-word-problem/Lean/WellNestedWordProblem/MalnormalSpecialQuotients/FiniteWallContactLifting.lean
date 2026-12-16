import WellNestedWordProblem.MalnormalSpecialQuotients.SeparatedWallContacts
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallDeckOrbits

/-! A shared finite wall label produces an actual contact by
a carrier in the same finite-quotient class. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {L V : Type} [Finite V] {E : L → L → Prop} (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTFiniteWallContactLifting : MulAction (loops X o) (sites X o) := Development.deck X o

attribute [local instance] deckWallAction

structure DevelopedEdge (a : L) where
  initial : sites X o
  terminal : sites X o
  advance : terminal.val=initial.val*gen E a
  projects : X.edge a (proj X o initial) (proj X o terminal)

variable {X o}
variable {a : L}

def DevelopedEdge.physicalWall (d : DevelopedEdge X o a) : PhysicalWall E :=
  ⟨a,QuotientGroup.mk d.initial.val⟩

def DevelopedEdge.finiteWall {Q : Type} [Group Q] (d : DevelopedEdge X o a) (ρ : Artin E →* Q) :
    DoubleDot.Hyperplane (finiteCover X ρ) :=
  DoubleDot.wall (finiteCover X ρ) a
    (lift_edge X ρ a (ρ d.initial.val) (ρ (d.initial.val*gen E a)) d.projects (map_mul ρ ..))

omit [Finite V] in
theorem DevelopedEdge.wall_cuts {B : Set (sites X o)} (d : DevelopedEdge X o a)
    (h₁ : d.initial∈B) (h₂ : d.terminal∈B) : wallCuts d.physicalWall B := by
  classical
  let w : Index E a := QuotientGroup.mk d.initial.val
  have step := physical_side_step E a w d.initial.val a true
  have yes : crossesPhysical E a w a true d.initial.val := ⟨rfl,rfl⟩
  simp only [yes,ite_true] at step
  change physicalSide E a w (d.initial.val*gen E a)= !physicalSide E a w d.initial.val at step
  rw [←d.advance] at step
  intro sign
  by_cases sign_at_start : physicalSide E a w d.initial.val=sign
  · exact ⟨d.initial,h₁,sign_at_start⟩
  · refine ⟨d.terminal,h₂,?_⟩
    change physicalSide E a w d.terminal.val=sign
    rw [step]
    cases hs : physicalSide E a w d.initial.val <;> cases sign <;> simp_all

section
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G Q : Type} [GroupLaw G] [Group Q]
variable (e : G≃*loops X o) (ρ : Artin E→*Q)

/-- Equal labels in the voltage cover produce a translation
contact with the same class as the original carrier. -/
theorem marked_contact_of_finite_wall_match (N : FiniteIndexNormalSubgroup G)
    (within : ∀ k : loops X o, ρ k.val=1 → e.symm k∈N.toSubgroup)
    (B : Set (sites X o)) (g : G) (u v : DevelopedEdge X o a)
    (left : v.initial∈(e g)•B) (right : v.terminal∈(e g)•B)
    (same : u.finiteWall ρ=v.finiteWall ρ) :
    ∃ h∈markedContact X o e u.physicalWall B,
      (QuotientGroup.mk' N.toSubgroup) h=(QuotientGroup.mk' N.toSubgroup) g := by
  obtain ⟨k,zero,read⟩ := same_finite_wall_has_deck_translate X o ρ a u.initial v.initial u.projects v.projects same
  have wEq : k•u.physicalWall=v.physicalWall := congrArg (Sigma.mk a) read
  let h := (e.symm k)⁻¹*g
  have eH : e h=k⁻¹*(e g) := by simp [h]
  have incident := (wall_cuts_deck_translate X o k⁻¹ v.physicalWall ((e g)•B)).mpr (v.wall_cuts left right)
  have back : k⁻¹•v.physicalWall=u.physicalWall :=
    (congrArg (k⁻¹•·) wEq.symm).trans (inv_smul_smul k u.physicalWall)
  have contact : h∈markedContact X o e u.physicalWall B := by
    change wallCuts u.physicalWall ((e h)•B)
    rw [eH,mul_smul]
    exact Eq.mp (congrArg (fun w : PhysicalWall E => wallCuts w (k⁻¹•((e g)•B))) back) incident
  refine ⟨h,contact,?_⟩
  let q := QuotientGroup.mk' N.toSubgroup
  have killed : q (e.symm k)=1 := (QuotientGroup.eq_one_iff _).mpr (within k zero)
  change q ((e.symm k)⁻¹*g)=q g
  rw [map_mul,map_inv,killed,inv_one,one_mul]

/-- When the pair of physical-wall contacts has been separated,
they cannot both occur as finite wall labels on a single lifted
carrier in a specified coarse class. -/
theorem no_two_wall_matches_in_separated_fiber (N₀ N : FiniteIndexNormalSubgroup G)
    (refines : N.toSubgroup≤N₀.toSubgroup)
    (within : ∀ k : loops X o, ρ k.val=1 → e.symm k∈N.toSubgroup)
    (B : Set (sites X o)) (g : G) {b : L} (u v : DevelopedEdge X o a) (u' v' : DevelopedEdge X o b)
    (left : v.initial∈(e g)•B) (right : v.terminal∈(e g)•B)
    (left' : v'.initial∈(e g)•B) (right' : v'.terminal∈(e g)•B)
    (coarse : G⧸N₀.toSubgroup) (gClass : (QuotientGroup.mk' N₀.toSubgroup) g=coarse)
    (separated : ImagesDisjoint N
      (markedContact X o e u.physicalWall B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=coarse})
      (markedContact X o e u'.physicalWall B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=coarse})) :
    ¬ (u.finiteWall ρ=v.finiteWall ρ ∧ u'.finiteWall ρ=v'.finiteWall ρ) := by
  rintro ⟨first,second⟩
  obtain ⟨h,hC,hq⟩ := marked_contact_of_finite_wall_match e ρ N within B g u v left right first
  obtain ⟨k,kC,kq⟩ := marked_contact_of_finite_wall_match e ρ N within B g u' v' left' right' second
  have hCoarse := (QuotientGroup.eq.mpr (refines (QuotientGroup.eq.mp hq))).trans gClass
  have kCoarse := (QuotientGroup.eq.mpr (refines (QuotientGroup.eq.mp kq))).trans gClass
  exact separated h ⟨hC,hCoarse⟩ k ⟨kC,kCoarse⟩ (hq.trans kq.symm)

end
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_contact_of_finite_wall_match
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.no_two_wall_matches_in_separated_fiber
