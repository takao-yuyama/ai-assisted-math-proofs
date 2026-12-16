import WellNestedWordProblem.MalnormalSpecialQuotients.JoinedArtinBankActions
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedArtinInnerBounds

/-! The oriented joined wall signs translate together with
the exterior collars. Proper separation on one inner orbit
then gives proper separation at every outer site. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I]
variable {δ M : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)
local notation "BMove" => (moveOccupiedArtinBank ir iso)

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Turn" => (selectedTurnSetForWall C active ir convex overlap wide)
local notation "AtTurn" => (WallTurnAt C active ir convex overlap wide)

variable (collars : ∀ (g : G) i (x : sites X o),g • x∈C (g • i) ↔ x∈C i)
variable (labels : ∀ (g : G) (b c : OccupiedArtinBank X o),
  occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b)=occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g c) ↔ occupiedBankLabel b=occupiedBankLabel c)
variable (chosen : ∀ (g : G) i (b : OccupiedArtinBank X o),
  occupiedBankActive active (g • i) (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b) ↔ occupiedBankActive active i b)

local notation "JAct" => (occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen)

theorem selected_artin_turn_set_natural (back : ∀ a i,(S a).NoBacktrackingAt i)
    (g : G) (w : Joined) (i : I) (x : sites X o) :
    letI := JAct
    g • x∈Turn (g • w) (g • i) ↔ x∈Turn w i := by
  classical
  let _ := JAct
  by_cases yes : ∃ t,AtTurn w i t
  · obtain ⟨t,fit⟩ := yes
    obtain ⟨u,moved,read⟩ := translated_wall_turn_exists C active ir convex overlap wide iso collars labels chosen g w i t fit
    rw [selected_turn_set_of_assigned_turn C active ir convex overlap wide back fit,
      selected_turn_set_of_assigned_turn C active ir convex overlap wide back moved]
    exact read x
  · have no : ¬∃ u,AtTurn (g • w) (g • i) u := by
      rintro ⟨u,moved⟩
      obtain ⟨t,here,_⟩ := translated_wall_turn_exists C active ir convex overlap wide iso collars labels chosen
        g⁻¹ (g • w) (g • i) u moved
      exact yes ⟨t,by simpa only [inv_smul_smul] using here⟩
    simp only [selectedTurnSetForWall,dite_eq_right no,dite_eq_right yes,Set.mem_empty_iff_false]

variable (base : sites X o)
local notation "Parity" => (fun c u=>classParity Classify developedBankSign c base u)

private theorem joined_artin_parity_change_base :
    letI := JAct
    ∀ (g : G) (w : Joined) x,Parity (g • w) (g • x)=Parity w x+Parity (g • w) (g • base) := by
  let _ := JAct
  intro g w x
  change classParity Classify developedBankSign (g • w) base (g • x)=_
  rw [class_parity_triangle Classify developedBankSign developed_bank_separators_finite (g • w) base (g • base) (g • x),
    joined_artin_parity_moves C active ir convex overlap wide iso collars labels chosen,add_comm]

@[instance_reducible] def artinOuterWallAction : MulAction G (Joined×ZMod 2) := by
  let _ := JAct
  exact orientedParityAction Parity base
    (joined_artin_parity_change_base C active ir convex overlap wide iso collars labels chosen base)
    (fun w=>class_parity_refl Classify developedBankSign w base)

@[instance_reducible] def artinOuterSiteAction : MulAction G (CollaredSites C) :=
  collaredSiteAction fun g i x h=>(collars g i x).mpr h

local notation "Outer" => (orientedOuterWallSign (C:=C) Parity Turn)

include iso collars labels chosen in
theorem artin_outer_oriented_sign_is_natural (back : ∀ a i,(S a).NoBacktrackingAt i) :
    ∀ (g : G) (w : Joined×ZMod 2) (x : CollaredSites C),
      Outer ((artinOuterWallAction C active ir convex overlap wide iso collars labels chosen base).smul g w)
        ((artinOuterSiteAction C collars).smul g x)=Outer w x := by
  let _ := JAct
  exact oriented_outer_wall_sign_natural Parity base
    (joined_artin_parity_change_base C active ir convex overlap wide iso collars labels chosen base)
    (fun w=>class_parity_refl Classify developedBankSign w base)
    (fun g i x h=>(collars g i x).mpr h) Turn
    (fun g w i x=>selected_artin_turn_set_natural C active ir convex overlap wide iso collars labels chosen back g w i x.val)

include iso collars labels chosen in
theorem artin_outer_oriented_wall_separation_proper
    (back : ∀ a i,(S a).NoBacktrackingAt i) (J : ℕ) (pos : 0<J)
    (linear : ∀ x y : sites X o,(metric X o).d x y/J≤
      (physicalSeparators (joinedArtinSide Classify base) x y).ncard)
    (proper : ∀ r,{g : G | (metric X o).d base (g • base)≤r}.Finite) :
    ∀ (x : CollaredSites C) r,{g : G |
      (physicalSeparators Outer x ((artinOuterSiteAction C collars).smul g x)).ncard≤r}.Finite := by
  let _ := artinOuterWallAction C active ir convex overlap wide iso collars labels chosen base
  let _ := artinOuterSiteAction C collars
  exact proper_wall_separation_at_every_site Outer
    (artin_outer_oriented_sign_is_natural C active ir convex overlap wide iso collars labels chosen base back)
    (oriented_artin_outer_separators_finite C active ir convex overlap wide base) (.inl base)
    (oriented_artin_inner_orbit_is_proper C active ir convex overlap wide base J pos linear proper)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artin_outer_oriented_wall_separation_proper
