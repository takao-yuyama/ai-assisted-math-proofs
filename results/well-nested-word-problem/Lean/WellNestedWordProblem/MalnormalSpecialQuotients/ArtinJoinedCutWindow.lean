import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFirstTurnCut

/-! A robust native wall is already a single-crossing joined
wall, or its first turn supplies another one nearby. Reversing
the ambient arc handles the choice of which way the return lies. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V I J : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M κ H : ℕ}

local notation "Sign" => (developedBankSign (X:=X) (o:=o))

omit [Finite V] in
theorem joined_crossing_reverse_iff (classify : PhysicalWall E×Bool→J) (p : Arc (metric X o)) (c : J)
    {k : ℕ} (valid : k < p.n) :
    classParity classify Sign c (p.rev.v (p.n-(k+1))) (p.rev.v (p.n-(k+1)+1))≠0 ↔
      classParity classify Sign c (p.v k) (p.v (k+1))≠0 := by
  have first : p.rev.v (p.n-(k+1))=p.v (k+1) := by
    simpa only [TriangleCore.Arc.rev] using congrArg p.v (show p.n-(p.n-(k+1))=k+1 by omega)
  have last : p.rev.v (p.n-(k+1)+1)=p.v k := by
    simpa only [TriangleCore.Arc.rev] using congrArg p.v (show p.n-(p.n-(k+1)+1)=k by omega)
  rw [first,last,class_parity_comm classify Sign c]

omit [Finite V] in
theorem single_joined_crossing_of_reverse (classify : PhysicalWall E×Bool→J) (p : Arc (metric X o))
    {c : J} {k : ℕ} (only : SingleJoinedCrossing classify p.rev c k) :
    SingleJoinedCrossing classify p c (p.n-(k+1)) := by
  have kn : k < p.n := only.1
  have vn : p.n-(k+1) < p.n := by omega
  have doubleRev : p.n-(p.n-(k+1)+1)=k := by omega
  have changed := (joined_crossing_reverse_iff classify p c vn).mp (doubleRev.symm ▸ only.2.1)
  refine ⟨vn,changed,?_⟩
  intro j jn hit
  have eq := only.2.2 (p.n-(j+1)) (by change _ < p.n; omega)
    ((joined_crossing_reverse_iff classify p c jn).mpr hit)
  omega

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))

theorem single_joined_crossing_near_robust_native_cut
    (hyp : Rips.FourPoint (metric X o) δ) (track : CollarRouteTracking (metric X o) δ M κ)
    (tall : RichCollarTurns C active S H) (gated : ∀ i,Gated (metric X o) (C i))
    (Q cut width : ℕ) (height : Q+2*κ < H) (widthLarge : 4*κ < width) (widthCut : cut < width)
    (largeOverlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (2*κ) Q)
    (horizontal : UniformHorizontalCut C active κ cut)
    (p : Arc (metric X o)) {left right : ℕ} (lr : left ≤ right) (rv : right ≤ p.n)
    (room : right-left+6*κ+2*Q+1+width ≤ H)
    (w : PhysicalWall E)
    (farL : p.v left∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ)
    (farR : p.v right∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ)
    (separated : developedArtinSign w (p.v left)≠developedArtinSign w (p.v right)) :
    let pad := right-left+4*κ+Q+1+width
    ∃ c k,left ≤ k+pad ∧ k+1 ≤ right+pad ∧ SingleJoinedCrossing Classify p c k := by
  let pad := right-left+4*κ+Q+1+width
  change ∃ c k,left ≤ k+pad ∧ k+1 ≤ right+pad ∧ SingleJoinedCrossing Classify p c k
  obtain ⟨k,a,d,kl,kr,rfl,points,unique⟩ := developed_artin_unique_cut_in_window ir w p lr rv separated
  let c := Classify (d.physicalWall,true)
  have changed : classParity Classify Sign c (p.v k) (p.v (k+1))≠0 :=
    (joined_parity_change_on_native_crossing C active ir convex overlap wide hyp p points c).mpr ⟨true,rfl⟩
  classical
  by_cases once : ∀ j < p.n,classParity Classify Sign c (p.v j) (p.v (j+1))≠0 → j=k
  · exact ⟨c,k,by omega,by omega,kr.trans_le rv,changed,once⟩
  have other : ∃ j,j < p.n ∧ classParity Classify Sign c (p.v j) (p.v (j+1))≠0 ∧ j≠k := by
    by_contra none
    apply once
    intro j jn hit
    by_contra different
    exact none ⟨j,jn,hit,different⟩
  obtain ⟨j,jn,hit,ne⟩ := other
  obtain ⟨e,t,z,_,zlo,zhi,atZ,same,different⟩ :=
    another_joined_crossing_uses_distinct_bank C active ir convex overlap wide hyp p ne jn true unique hit
  obtain ⟨m,mlo,mhi,atM⟩ := native_crossing_hits_bank p points true
  have mv : m ≤ p.n := by omega
  have zv : z ≤ p.n := by omega
  have far (x : sites X o) (away : x∉Superconvex.neighborhood (metric X o) (developedNativeSupport d.physicalWall) κ) :
      x∉Superconvex.neighborhood (metric X o) (d.nativeBank true).sites κ := by
    rintro ⟨x',atBank,close⟩
    exact away ⟨x',d.bank_sites_in_native_support true atBank,close⟩
  rcases Nat.le_total m z with forward|backward
  · obtain ⟨c',v,lo,hi,only⟩ :=
      forward_joined_turn_supplies_single_crossing C active ir convex overlap wide hyp track tall gated
        Q cut width height widthLarge widthCut largeOverlap horizontal p same different
        (by omega) (by omega) rv forward zv atM atZ (far _ farL) (far _ farR) (by omega)
    exact ⟨c',v,by omega,by dsimp [pad]; omega,only⟩
  · let flip (j : ℕ) := p.n-j
    have rvEq (j : ℕ) (valid : j ≤ p.n) : p.rev.v (flip j)=p.v j := by
      simp [TriangleCore.Arc.rev,flip,Nat.sub_sub_self valid]
    have atM' : p.rev.v (flip m)∈(d.nativeBank true).sites := (rvEq m mv).symm ▸ atM
    have atZ' : p.rev.v (flip z)∈(e.nativeBank t).sites := (rvEq z zv).symm ▸ atZ
    have farL' : p.rev.v (flip right)∉Superconvex.neighborhood (metric X o) (d.nativeBank true).sites κ := by
      rw [rvEq right rv]
      exact far _ farR
    have farR' : p.rev.v (flip left)∉Superconvex.neighborhood (metric X o) (d.nativeBank true).sites κ := by
      rw [rvEq left (lr.trans rv)]
      exact far _ farL
    have leftM : flip right ≤ flip m := by dsimp [flip]; omega
    have mRight : flip m ≤ flip left := by dsimp [flip]; omega
    have forward' : flip m ≤ flip z := by dsimp [flip]; omega
    have enough : flip left-flip m+6*κ+2*Q+1+width ≤ H := by dsimp [flip]; omega
    obtain ⟨c',v,lo,hi,only⟩ :=
      forward_joined_turn_supplies_single_crossing C active ir convex overlap wide hyp track tall gated
        Q cut width height widthLarge widthCut largeOverlap horizontal p.rev same different
        leftM mRight (Nat.sub_le ..) forward' (Nat.sub_le ..) atM' atZ' farL' farR' enough
    have nv : v < p.n := only.1
    exact ⟨c',p.n-(v+1),by dsimp [flip,pad] at *; omega,
      by dsimp [flip,pad] at *; omega,single_joined_crossing_of_reverse Classify p only⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.single_joined_crossing_near_robust_native_cut
