import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedCutWindow
import WellNestedWordProblem.CubicalGeometry.SingleCrossingWindows
import WellNestedWordProblem.CubicalGeometry.CoarsenedWallAction

/-! The joined Artin walls separate the endpoints of a geodesic
at a linear rate. Each disjoint interval of a fixed length
contains the only crossing of one of those joined walls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Classical
noncomputable section

variable {L V I J : Type} {E : L→L→Prop} {X : Local E V} {o : V}

local notation "Sign" => (developedBankSign (X:=X) (o:=o))

def joinedArtinSide (classify : PhysicalWall E×Bool→J) (base : sites X o) (w : J) (x : sites X o) : Bool :=
  decide (classParity classify Sign w base x=1)

theorem joined_artin_side_diff_iff (classify : PhysicalWall E×Bool→J)
    (base : sites X o) (c : J) (x y : sites X o) :
    joinedArtinSide classify base c x≠joinedArtinSide classify base c y ↔
      classParity classify Sign c x y≠0 := by
  have read := class_parity_triangle classify Sign developed_bank_separators_finite c base x y
  have all (z : ZMod 2) : z=0 ∨ z=1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain h|h := all (classParity classify Sign c base x) <;>
    obtain last|last := all (classParity classify Sign c x y) <;>
    simp [joinedArtinSide,read,h,last,show (1 : ZMod 2)+1=0 by decide]

theorem joined_artin_side_separators_finite (classify : PhysicalWall E×Bool→J) (base x y : sites X o) :
    (physicalSeparators (joinedArtinSide classify base) x y).Finite := by
  apply ((developed_bank_separators_finite x y).image classify).subset
  intro c entry
  have jump := (joined_artin_side_diff_iff classify base c x y).mp entry
  exact parity_changed_class_support classify Sign x y jump

variable [Finite V] [Fintype L] {δ M κ : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))

omit [Finite V] in
theorem developed_robust_native_cut_all_sites (ir : ∀ a,¬ E a a) (R : ℕ) :
    ∃ B,∀ x y : sites X o,B < (metric X o).d x y →
      ∃ w : PhysicalWall E,
        w∉wallNearSite (metric X o) developedNativeSupport R x ∧
        w∉wallNearSite (metric X o) developedNativeSupport R y ∧
        developedArtinSign w x≠developedArtinSign w y := by
  have separates (B : ℕ) : ∃ J : ℕ,∀ i : Unit,∀ x∈(Set.univ : Set (sites X o)),∀ y∈(Set.univ : Set (sites X o)),
      J < (metric X o).d x y →
      B < ((Set.univ : Set (PhysicalWall E))∩physicalSeparators developedArtinSign x y).ncard := by
    refine ⟨B,?_⟩
    intro i x _ y _ h
    rw [Set.univ_inter]
    change B < (physicalSeparators (nativeArtinSign (E:=E)) x.val y.val).ncard
    exact h.trans_le (native_artin_separators_dominate_distance ir x.val y.val)
  obtain ⟨B,cut⟩ := robust_developed_horizontal_cut_on (fun _ : Unit=>Set.univ) (fun _=>Set.univ) separates R
  refine ⟨B,?_⟩
  intro x y long
  obtain ⟨w,_,left,right,yes⟩ := cut () x (Set.mem_univ _) y (Set.mem_univ _) long
  exact ⟨w,left,right,yes x y (by rw [(metric X o).refl]; omega) (by rw [(metric X o).refl]; omega)⟩

omit [Finite V] in
theorem uniformly_robust_developed_native_cut (R : ℕ) (ir : ∀ a,¬E a a) :
    ∃ B,∀ {U : Type} (Z : Local E U) (p : U) (x y : sites Z p),B<(metric Z p).d x y →
      ∃ w : PhysicalWall E,
        w∉wallNearSite (metric Z p) developedNativeSupport R x ∧
        w∉wallNearSite (metric Z p) developedNativeSupport R y ∧
        developedArtinSign w x≠developedArtinSign w y := by
  classical
  obtain ⟨T,bound⟩ := uniformly_many_artin_walls_near_site (E:=E) R
  refine ⟨T+T,?_⟩
  intro U Z p x y far
  let Ax := wallNearSite (wordMetric E) nativeArtinSupport R x.val
  let Ay := wallNearSite (wordMetric E) nativeArtinSupport R y.val
  let separating := physicalSeparators (nativeArtinSign (E:=E)) x.val y.val
  have sat : ¬ separating⊆Ax∪Ay := by
    intro small
    have n := Set.ncard_le_ncard small
      ((native_artin_wall_supports_locally_finite x.val R).union
        (native_artin_wall_supports_locally_finite y.val R))
    have plus := Set.ncard_union_le Ax Ay
    have bx : Ax.ncard≤T := bound x.val
    have by' : Ay.ncard≤T := bound y.val
    have lower : (metric Z p).d x y ≤ separating.ncard := native_artin_separators_dominate_distance ir x.val y.val
    omega
  obtain ⟨w,hw,out⟩ := Set.not_subset.mp sat
  refine ⟨w,?_,?_,hw⟩
  · rintro ⟨z,hz,near⟩
    exact out (.inl ⟨z.val,hz,near⟩)
  · rintro ⟨z,hz,near⟩
    exact out (.inr ⟨z.val,hz,near⟩)

omit [Fintype L] in
theorem linear_separation_for_joined_artin_walls_with_bound
    (B : ℕ) (robust : ∀ x y : sites X o,B < (metric X o).d x y →
      ∃ w : PhysicalWall E,
        w∉wallNearSite (metric X o) developedNativeSupport κ x ∧
        w∉wallNearSite (metric X o) developedNativeSupport κ y ∧
        developedArtinSign w x≠developedArtinSign w y)
    (hyp : Rips.FourPoint (metric X o) δ)
    (track : CollarRouteTracking (metric X o) δ M κ)
    (gated : ∀ i,Gated (metric X o) (C i))
    (Q cut : ℕ)
    (largeOverlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (2*κ) Q)
    (horizontal : UniformHorizontalCut C active κ cut) :
    ∃ J : ℕ,0 < J ∧
      (∀ H : ℕ,B+1+6*κ+2*Q+1+(max (4*κ) cut+1) ≤ H → RichCollarTurns C active S H →
      ∀ base x y : sites X o,(metric X o).d x y/J ≤
        (physicalSeparators (joinedArtinSide Classify base) x y).ncard) := by
  let len := B+1
  let width := max (4*κ) cut+1
  let pad := len+4*κ+Q+1+width
  let size := 2*pad+len
  refine ⟨size,by dsimp [size,len]; omega,?_⟩
  intro H tall enough base x y
  obtain ⟨p,first,last,length⟩ := geodesic X o x y
  rw [←length,←first,←last]
  apply linear_separation_of_single_crossing_windows (joinedArtinSide Classify base) p size
    (joined_artin_side_separators_finite Classify base p.first p.last)
  intro j
  let left := j.val*size+pad
  let right := left+len
  have windowEnd : right+pad=(j.val+1)*size := by
    rw [Nat.add_mul,one_mul]
    dsimp [left,right,size]
    omega
  have end_ : (j.val+1)*size≤p.n :=
    (Nat.le_div_iff_mul_le (by dsimp [size,len]; omega)).mp (Nat.succ_le_of_lt j.isLt)
  have lr : left ≤ right := by dsimp [right]; omega
  have rv : right ≤ p.n := by omega
  have dl : (metric X o).d (p.v left) (p.v right)=len := by
    rw [p.iso left right lr rv]
    dsimp [right]; omega
  have long : B < (metric X o).d (p.v left) (p.v right) := by rw [dl]; dsimp [len]; omega
  obtain ⟨w,awayL,awayR,separate⟩ := robust _ _ long
  have wLarge : 4*κ < width := Nat.lt_succ_of_le (Nat.le_max_left ..)
  have wCut : cut < width := Nat.lt_succ_of_le (Nat.le_max_right ..)
  have nearL : p.v left∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ := by
    rintro ⟨v,hv,d⟩
    exact awayL ⟨v,hv,d⟩
  have nearR : p.v right∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ := by
    rintro ⟨v,hv,d⟩
    exact awayR ⟨v,hv,d⟩
  have height : Q+2*κ < H := by omega
  have room : right-left+6*κ+2*Q+1+width ≤ H := by dsimp [right]; omega
  obtain ⟨c,k,one,two,only⟩ := single_joined_crossing_near_robust_native_cut C active ir convex overlap wide
    hyp track enough gated Q cut width height wLarge wCut largeOverlap horizontal p lr rv room w nearL nearR separate
  have widthEq : right-left+4*κ+Q+1+width=pad := by dsimp [right,pad]; omega
  rw [widthEq] at one two
  refine ⟨c,k,?_,?_,only.1,(joined_artin_side_diff_iff Classify base c _ _).mpr only.2.1,?_⟩
  · dsimp [left] at one
    omega
  · omega
  · intro i ii hit
    exact only.2.2 i ii ((joined_artin_side_diff_iff Classify base c _ _).mp hit)

theorem linear_separation_for_joined_artin_walls
    (hyp : Rips.FourPoint (metric X o) δ)
    (track : CollarRouteTracking (metric X o) δ M κ)
    (gated : ∀ i,Gated (metric X o) (C i))
    (Q cut : ℕ)
    (largeOverlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (2*κ) Q)
    (horizontal : UniformHorizontalCut C active κ cut) :
    ∃ need J : ℕ,0 < J ∧
      (∀ H : ℕ,need ≤ H → RichCollarTurns C active S H →
      ∀ base x y : sites X o,(metric X o).d x y/J ≤
        (physicalSeparators (joinedArtinSide Classify base) x y).ncard) := by
  obtain ⟨B,robust⟩ := developed_robust_native_cut_all_sites (X:=X) (o:=o) ir κ
  obtain ⟨J,pos,linear⟩ := linear_separation_for_joined_artin_walls_with_bound C active ir convex overlap wide B robust
    hyp track gated Q cut largeOverlap horizontal
  exact ⟨B+1+6*κ+2*Q+1+(max (4*κ) cut+1),J,pos,linear⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.linear_separation_for_joined_artin_walls
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.uniformly_robust_developed_native_cut
