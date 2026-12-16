import WellNestedWordProblem.CubicalGeometry.RelativeFilledTransversality

/-! A finite transverse family in the restriction to a filled
wall bank realizes a single tangent clique in that bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3000000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "D" => (filledMetric disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Sector" => (filledSectorSide disc K loops)
local notation "Carrier" => (filledRelativeCarrier disc K loops)
local notation "Transverse" => (filledWallsTransverseOn disc K loops)

theorem filled_relative_carrier_has_direction {S : Set V} {e : E} {x : V} (inside : x∈Carrier S e) :
    ∃ p : E,Src p=x ∧ x∈S ∧ Dst p∈S ∧ ∃ a : Bool,Side p=Sector e a := by
  rcases inside with ⟨atX,p,source,side,target⟩|⟨atX,p,source,side,target⟩
  · exact ⟨p,source,atX,target,true,side⟩
  · have read : Side p=(Side e)ᶜ := by
      rwa [filled_reverse_directed_side] at side
    exact ⟨p,source,atX,target,false,read⟩

include geometry embed in
theorem filled_transverse_family_in_bank_has_smaller_rank (f : E) (d : ℕ)
    (ambient : ∀ A : Finset E,
      (∀ x∈A,∀ y∈A,x≠y→FilledCornerTouch disc K x y)→A.card≤d)
    {I : Type} [Fintype I] (e : I→E)
    (tangent : ∀ i,Src (e i)∈Bank f ∧ Dst (e i)∈Bank f)
    (cross : ∀ i j,i≠j→Transverse (Bank f) (e i) (e j)) :
    Fintype.card I<d := by
  classical
  let S := Bank f
  have convex : Convex D S := fun _ hx _ hy _ h=>filled_wall_bank_convex disc K loops geometry embed f hx hy h
  let body (i : I) := Carrier S (e i)
  obtain ⟨x,common⟩ := filled_finite_convex_helly disc K loops geometry embed (Finset.univ : Finset I)
    body (fun i=>filled_relative_carrier_convex disc K loops geometry embed S convex (e i)) (by
      intro i _ j _
      by_cases eq : i=j
      · subst j
        have src : Src (e i)∈body i := .inl ⟨(tangent i).1,e i,rfl,rfl,(tangent i).2⟩
        exact ⟨Src (e i),src,src⟩
      · exact filled_transverse_relative_carriers_intersect disc K loops geometry embed convex (cross i j eq))
  have someDir (i : I) := filled_relative_carrier_has_direction disc K loops (common i (Finset.mem_univ _))
  choose p start atStart finish orient read using someDir
  have transverse (i j : I) (different : i≠j) : Transverse S (p i) (p j) :=
    filled_transverse_change_coorientation disc K loops (orient i) (orient j) (read i) (read j) (cross i j different)
  have inj : Function.Injective p := by
    intro i j eq
    by_contra different
    obtain ⟨z,_,inside,outside⟩ := transverse i j different true false
    change z∈Side (p i) at inside
    change z∉Side (p j) at outside
    exact outside (eq ▸ inside)
  let A : Finset E := Finset.univ.image p
  have size : A.card=Fintype.card I := by
    rw [show A=Finset.univ.image p from rfl,Finset.card_image_of_injective _ inj,Finset.card_univ]
  by_cases nonempty : Nonempty I
  · let i := Classical.choice nonempty
    obtain ⟨through,starts,bank⟩ := atStart i
    have dirs (g : E) (mem : g∈A) : Src g=Src through ∧ Dst g∈Bank through := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
      exact ⟨(start j).trans starts.symm,by
        have ⟨h,source,side⟩ := finish j
        exact ⟨h,source,side.trans bank.symm⟩⟩
    have clique (g : E) (inG : g∈A) (h : E) (inH : h∈A) (ne : g≠h) : FilledCornerTouch disc K g h := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp inG
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp inH
      exact filled_transverse_same_source_gives_corner disc K loops geometry embed convex
        (transverse j k (fun eq=>ne (congrArg p eq))) ((start j).trans (start k).symm)
        ((start j).symm ▸ atStart j) (finish j)
    rw [←size]
    exact filled_bank_clique_has_smaller_rank disc K loops geometry embed d ambient A dirs clique
  · let _ : IsEmpty I := not_nonempty_iff.mp nonempty
    have one : 1≤d := by simpa only [Finset.card_singleton] using ambient {f} (by simp)
    have positive : 0<d := by omega
    simpa using positive

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_transverse_family_in_bank_has_smaller_rank
