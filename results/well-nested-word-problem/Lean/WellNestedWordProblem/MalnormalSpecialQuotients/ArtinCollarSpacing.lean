import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCollarRefinement
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedWallLinearSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinStrongCollarGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarOverlapEnlargement

/-! Choose the spacing radius before taking the finite cover.
Every sufficiently spaced coordinate refinement has collars with
no backtracking and a proper, linearly separating joined wall
metric on its inner sites. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V I : Type} {E : L→L→Prop} (X : Local E V) (o : V) [Finite V]
variable (C : I→Set (sites X o)) (active : (a : L) → I → Index E a → Prop)
variable (ir : ∀ a,¬E a a) (δ M : ℕ)

structure SpacedArtinCollars where
  hyperbolic : Rips.FourPoint (metric X o) δ
  convex : ∀ i,Convex (metric X o) (C i)
  overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M
  wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2)
  back : ∀ a i,(selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide).NoBacktrackingAt i
  J : ℕ
  positive : 0 < J
  linear :
    let D := fun a=>BankTurnGeometry.wallSetoid
      (selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
    ∀ base x y : sites X o,(metric X o).d x y/J≤
      (physicalSeparators (joinedArtinSide (classifyNativeBank D) base) x y).ncard

omit [Finite V] in
private theorem interval_convex_is_zero_quasiconvex {U : Type} {D : Distance U} {A : Set U}
    (convex : Convex D A) : SetConvex D A 0 := by
  intro p first last i atI
  refine ⟨p.v i,convex p.first first p.last last (p.v i) ?_,by rw [D.refl]⟩
  rw [p.from_first i atI,p.to_last i atI,p.endpoints]
  omega

variable [Fintype L]

theorem choose_spacing_before_refining_artin_collars
    (hyperbolic : Rips.FourPoint (metric X o) δ)
    (occupied : ∀ i,(C i).Nonempty) (convex : ∀ i,Convex (metric X o) (C i))
    (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
    (cuts : ∀ κ,∃ cut,UniformHorizontalCut C active κ cut) :
    ∃ r : ℕ,∀ {U : Type} [Finite U] (Y : Local E U) (p : U)
      (e : sites X o≃sites Y p), (∀ x,(e x).val=x.val) →
      WallOriginsSeparate Y p r →
      Nonempty (SpacedArtinCollars Y p (fun i=>e '' C i) active ir δ M) := by
  obtain ⟨κ,track⟩ := alternating_collar_routes_track_uniform δ (2*δ+1) M
  obtain ⟨cut,horizontal⟩ := cuts κ
  obtain ⟨B,robust⟩ := uniformly_robust_developed_native_cut κ ir
  let Q := M+2*(2*κ+4*δ+1)
  let need := B+1+6*κ+2*Q+1+(max (4*κ) cut+1)
  let H := max need (Q+1)
  let r := max (H+2) (collarTurnThreshold δ (2*δ+1) M+2)
  have longer {i j : I} (distinct : i≠j) :
      OverlapBound (metric X o) (C i) (C j) (2*κ) Q :=
    overlap_enlarges_for_convex_sets (geodesic X o) δ M (2*κ) hyperbolic
      (interval_convex_is_zero_quasiconvex (convex i))
      (interval_convex_is_zero_quasiconvex (convex j)) (overlap distinct)
  refine ⟨r,?_⟩
  intro U finiteY Y p e coord wide
  let _ := finiteY
  let C' (i : I) := e '' C i
  have newHyp : Rips.FourPoint (metric Y p) δ := by
    intro x y z t
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨c,rfl⟩ := e.surjective z
    obtain ⟨d,rfl⟩ := e.surjective t
    simpa only [refined_development_isometric e coord] using hyperbolic a b c d
  have newConvex (i : I) : Convex (metric Y p) (C' i) := refined_convex_collar e coord (C i) (convex i)
  have newOverlap {i j : I} (diff : i≠j) : OverlapBound (metric Y p) (C' i) (C' j) (4*δ) M :=
    refined_collar_overlap e coord _ _ _ _ (overlap diff)
  have newLong {i j : I} (diff : i≠j) : OverlapBound (metric Y p) (C' i) (C' j) (2*κ) Q :=
    refined_collar_overlap e coord _ _ _ _ (longer diff)
  have newGates (i : I) : Gated (metric Y p) (C' i) :=
    convex_sites_gated Y p _ ((occupied i).image e) (newConvex i)
  have wide' : WallOriginsSeparate Y p (collarTurnThreshold δ (2*δ+1) M+2) :=
    fun a x y u v l h same dist=>wide a x y u v l h same (dist.trans (Nat.le_max_right ..))
  have far : WallOriginsSeparate Y p (H+2) :=
    fun a x y u v l h same dist=>wide a x y u v l h same (dist.trans (Nat.le_max_left ..))
  have tracking : CollarRouteTracking (metric Y p) δ M κ := track (metric Y p) newHyp (geodesic Y p)
  have straight := selected_artin_collar_no_backtracking_of_spacing C' active ir newConvex
    newOverlap wide' newHyp tracking Q (show Q<H from (Nat.lt_succ_self Q).trans_le (Nat.le_max_right ..)) far newLong
  obtain ⟨J,positive,linear⟩ := linear_separation_for_joined_artin_walls_with_bound C' active ir newConvex
    newOverlap wide' B (robust Y p) newHyp tracking newGates Q cut newLong
    (refined_horizontal_wall_separation e coord C active κ cut horizontal)
  refine ⟨⟨newHyp,newConvex,newOverlap,wide',straight,J,positive,?_⟩⟩
  exact linear H (Nat.le_max_left ..)
    (selected_artin_turns_are_long_of_spacing C' active ir newConvex newOverlap wide' far)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.choose_spacing_before_refining_artin_collars
