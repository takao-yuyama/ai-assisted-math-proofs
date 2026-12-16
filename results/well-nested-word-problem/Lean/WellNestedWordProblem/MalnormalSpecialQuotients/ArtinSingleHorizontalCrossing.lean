import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedCrossingBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.HorizontalSecondTurn

/-! A robust horizontal cut found well inside a tracked collar
window gives a joined wall that crosses the full geodesic only
once, even if the geodesic leaves the collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M κ H : ℕ}

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Sign" => (developedBankSign (X:=X) (o:=o))

def RichCollarTurns (geometry : (a : L)→BankTurnGeometry (metric X o) (ArtinNativeBank X o a)
    (SelectedArtinTurns X o a C (active a)) I δ M) (H : ℕ) : Prop :=
  ∀ a,∀ {b c t},b≠c → (geometry a).attach b t → (geometry a).attach c t →
    ∀ x ∈ (geometry a).bank b∩(geometry a).turn t,∀ y ∈ (geometry a).turn t∩(geometry a).bank c,H ≤ (metric X o).d x y

def SingleJoinedCrossing {J : Type} (classify : PhysicalWall E×Bool→J) (p : Arc (metric X o))
    (c : J) (k : ℕ) : Prop :=
  k < p.n ∧ classParity classify Sign c (p.v k) (p.v (k+1))≠0 ∧
    ∀ i < p.n,classParity classify Sign c (p.v i) (p.v (i+1))≠0 → i=k

theorem horizontal_joined_wall_crosses_only_once
    (hyp : Rips.FourPoint (metric X o) δ)
    (track : CollarRouteTracking (metric X o) δ M κ)
    (tall : RichCollarTurns C active S H)
    (gated : ∀ i,Gated (metric X o) (C i))
    (p : Arc (metric X o)) (i : I) (Q : ℕ) (height : Q+2*κ < H)
    (otherOverlap : ∀ j,j≠i → OverlapBound (metric X o) (C i) (C j) (2*κ) Q)
    {bottom left right top : ℕ} (padL : bottom+Q ≤ left) (lr : left ≤ right)
    (padR : right+Q ≤ top) (valid : top ≤ p.n)
    (nearL : p.v bottom ∈ Superconvex.neighborhood (metric X o) (C i) κ)
    (nearR : p.v top ∈ Superconvex.neighborhood (metric X o) (C i) κ)
    (w : PhysicalWall E) (unturned : ¬active w.1 i w.2)
    (farL : p.v left∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ)
    (farR : p.v right∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ)
    (cross : developedArtinSign w (p.v left)≠developedArtinSign w (p.v right)) :
    ∃ c k,left ≤ k ∧ k < right ∧ SingleJoinedCrossing Classify p c k := by
  obtain ⟨k,a,d,before,after,rfl,points,unique⟩ := developed_artin_unique_cut_in_window ir w p lr (by omega) cross
  let c := Classify (d.physicalWall,true)
  refine ⟨c,k,before,after,by omega,?_,?_⟩
  · exact (joined_parity_change_on_native_crossing C active ir convex overlap wide hyp p points c).mpr ⟨true,rfl⟩
  · intro j jn changed
    by_contra different
    obtain ⟨e,t,z,_,z₁,z₂,atZ,same,distinct⟩ :=
      another_joined_crossing_uses_distinct_bank C active ir convex overlap wide hyp p different jn true unique changed
    obtain ⟨m,m₁,m₂,atM⟩ := native_crossing_hits_bank p points true
    have noHere (turn : SelectedArtinTurns X o a C (active a)) (h : (S a).attach (d.nativeBank true) turn) :
        (S a).collar turn≠i := by
      intro eq
      have h' : active a turn.1 (QuotientGroup.mk d.initial.val) := h.1
      have eq' : turn.1=i := eq
      exact unturned (eq' ▸ h')
    have away (pnt : sites X o) (far : pnt∉Superconvex.neighborhood (metric X o) (developedNativeSupport d.physicalWall) κ) :
        pnt∉Superconvex.neighborhood (metric X o) ((S a).bank (d.nativeBank true)) κ := by
      rintro ⟨x,hx,near⟩
      exact far ⟨x,d.bank_sites_in_native_support true hx,near⟩
    exact (S a).no_second_bank_deep_in_horizontal_collar hyp (geodesic X o) track (fun {_ _ _} ne ha hb=>tall a ne ha hb)
      p Q height i gated otherOverlap noHere padL (by omega) (by omega) padR valid (by omega)
      atM atZ (away _ farL) (away _ farR) nearL nearR same distinct

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.horizontal_joined_wall_crosses_only_once
