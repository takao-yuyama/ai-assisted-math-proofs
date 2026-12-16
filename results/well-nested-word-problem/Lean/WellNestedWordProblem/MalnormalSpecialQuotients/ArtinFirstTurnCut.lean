import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSingleHorizontalCrossing

/-! If the first joined wall crosses twice in the forward
direction, track its first turn. A robust horizontal cut deep
inside this turn supplies a nearby single-crossing wall. -/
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

def UniformHorizontalCut (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
    (κ J : ℕ) : Prop :=
  ∀ i,∀ x ∈ C i,∀ y ∈ C i,J < (metric X o).d x y →
    ∃ w : PhysicalWall E, (¬active w.1 i w.2) ∧
      w∉wallNearSite (metric X o) developedNativeSupport (2*κ) x ∧
      w∉wallNearSite (metric X o) developedNativeSupport (2*κ) y ∧
      ∀ x' y',(metric X o).d x x' ≤ κ → (metric X o).d y y' ≤ κ →
        developedArtinSign w x'≠developedArtinSign w y'

theorem forward_joined_turn_supplies_single_crossing
    (hyp : Rips.FourPoint (metric X o) δ) (track : CollarRouteTracking (metric X o) δ M κ)
    (tall : RichCollarTurns C active S H) (gated : ∀ i,Gated (metric X o) (C i))
    (Q J width : ℕ) (height : Q+2*κ < H) (widthLarge : 4*κ < width) (widthCut : J < width)
    (largeOverlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (2*κ) Q)
    (horizontal : UniformHorizontalCut C active κ J)
    (p : Arc (metric X o)) {a : L} {b b' : ArtinNativeBank X o a}
    (same : (S a).SameWall b b') (different : b≠b')
    {left mid right finish : ℕ} (lm : left ≤ mid) (mr : mid ≤ right) (rv : right ≤ p.n)
    (mf : mid ≤ finish) (finish_ : finish ≤ p.n)
    (met : p.v mid∈b.sites) (stop : p.v finish∈b'.sites)
    (awayL : p.v left∉Superconvex.neighborhood (metric X o) b.sites κ)
    (awayR : p.v right∉Superconvex.neighborhood (metric X o) b.sites κ)
    (room : right-mid+6*κ+2*Q+1+width ≤ H) :
    ∃ c k,mid ≤ k ∧ k+1 ≤ right+(right-mid)+4*κ+Q+1+width ∧ SingleJoinedCrossing Classify p c k := by
  obtain ⟨t,q,_,onBank,long,within,trackQ⟩ :=
    (S a).first_turn_track_between_two_banks hyp (geodesic X o) track
      (fun {_ _ _} ne ha hb=>tall a ne ha hb) p mf finish_ same different met stop
  let i := (S a).collar t
  have ins (j : ℕ) (inRange : j ≤ q.n) : q.v j∈C i := (S a).inside t (within j inRange)
  let l := right-mid+2*κ+Q+1
  let r := l+width
  have budget : r+4*κ+Q ≤ q.n := by dsimp [l,r]; omega
  have wtrack (j : ℕ) (valid : j ≤ q.n) :
      ∃ k,mid ≤ k ∧ k ≤ p.n ∧ (metric X o).d (q.v j) (p.v k) ≤ κ := by
    obtain ⟨k,hlo,hhi,near⟩ := trackQ j valid
    exact ⟨k,hlo,hhi.trans finish_,near⟩
  obtain ⟨s,u,v,z,zv,ms,su,uv,vz,upto,nearS,nearZ,nearU,nearV⟩ :=
    padded_first_turn_window ((S a).bankGated b) p q κ Q width lm mr rv met awayL awayR onBank ins wtrack widthLarge budget
  have distance : (metric X o).d (q.v l) (q.v r)=width := by
    rw [q.iso l r (by dsimp [r]; omega) (by omega)]
    dsimp [r]; omega
  obtain ⟨w,selected,farU,farV,robust⟩ :=
    horizontal i (q.v l) (ins l (by dsimp [r] at budget; omega)) (q.v r) (ins r (by omega))
      (distance.symm ▸ widthCut)
  obtain ⟨c,k,uk,kv,only⟩ := horizontal_joined_wall_crosses_only_once C active ir convex overlap wide
    hyp track tall gated p i Q height (fun j ne=>largeOverlap (Ne.symm ne))
    su uv.le vz zv nearS nearZ w selected
    (far_from_developed_support_after_tracking farU nearU)
    (far_from_developed_support_after_tracking farV nearV)
    (robust _ _ nearU nearV)
  refine ⟨c,k,by omega,?_,only⟩
  change v ≤ right+r+2*κ at upto
  dsimp [r,l] at upto
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.forward_joined_turn_supplies_single_crossing
