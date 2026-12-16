import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOuterCollarWallSides
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedCollarProperness

/-! Linear separation on the inner sites controls the number
of oriented outer walls needed to separate points in one
group orbit. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)]
variable {δ M : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))
local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Turn" => (selectedTurnSetForWall C active ir convex overlap wide)

variable (base : sites X o)
local notation "Parity" => (fun c u=>classParity Classify developedBankSign c base u)
local notation "Outer" => (orientedOuterWallSign (C:=C) Parity Turn)

theorem oriented_artin_outer_separators_finite (x y : CollaredSites C) :
    (physicalSeparators Outer x y).Finite := by
  apply oriented_outer_separators_finite
  · intro u v
    apply ((developed_bank_separators_finite u v).image Classify).subset
    intro c different
    change classParity Classify developedBankSign c base u≠classParity Classify developedBankSign c base v at different
    have moves : classParity Classify developedBankSign c u v≠0 := by
      intro no
      apply different
      rw [class_parity_triangle Classify developedBankSign developed_bank_separators_finite c base u v,no,add_zero]
    exact parity_changed_class_support Classify developedBankSign u v moves
  · intro i x
    exact selected_turn_corrections_finite C active ir convex overlap wide i x.val

theorem oriented_artin_inner_orbit_is_proper (J : ℕ) (pos : 0<J)
    (separates : ∀ x y : sites X o,(metric X o).d x y/J≤
      (physicalSeparators (joinedArtinSide Classify base) x y).ncard)
    (proper : ∀ r,{g : G | (metric X o).d base (g • base)≤r}.Finite) :
    ∀ r,{g : G | (physicalSeparators Outer (.inl base) (.inl (g • base))).ncard≤r}.Finite := by
  intro r
  apply (proper ((r+1)*J)).subset
  intro g hg
  have finite := oriented_artin_outer_separators_finite C active ir convex overlap wide base
  have bound := (separates base (g • base)).trans
    ((inner_wall_separator_count_le_oriented Parity Turn finite base (g • base)).trans hg)
  have smaller : (metric X o).d base (g • base)<(r+1)*J :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le bound)
  exact smaller.le

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.oriented_artin_inner_orbit_is_proper
