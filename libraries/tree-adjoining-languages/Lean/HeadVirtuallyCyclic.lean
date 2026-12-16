import CyclicWeightCoordinates
import PathGrowth

/-! Reconcile the finite-right-coset and coordinate forms of virtually cyclic
used in checked path languages and transport of parent/child frames. -/

namespace TreeAdjoiningLanguages.HeadVirtuallyCyclic

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages MullerSchupp.CyclicWeightCoordinates

variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

private theorem inv_zpow (z : G) (i : Int) : ι (zpow z i) = zpow z (-i) := by
  apply Eq.symm; apply MullerSchupp.PathGrowth.inv_unique
  rw [← zpow_add,show i + -i = 0 by omega]; rfl

private theorem signed_zpow (z : G) (i : Int) : ∃ n, UpToInv (zpow z i) (pow z n) := by
  cases i with
  | ofNat n => exact ⟨n,Or.inl rfl⟩
  | negSucc n => exact ⟨n+1, Or.inr (pow_inv z _)⟩

theorem cover_of_infinite_vc (s : Subgroup G) (big : InfiniteSet s.mem) (vc : VirtuallyCyclic s.mem) :
    Nonempty (CyclicCover s) := by
  classical
  obtain ⟨z,_,xs,_,represents⟩ := vc
  have inf : InfiniteOrder z := by
    intro p pos torsion
    let powers := (List.range p).flatMap fun n => [pow z n,ι (pow z n)]
    let finite := xs.flatMap fun r => powers.map fun x => x ⋆ r
    obtain ⟨g,hg,away⟩ := big finite
    obtain ⟨r,hr,n,eq⟩ := represents g hg
    rw [pow_mod torsion n] at eq
    apply away
    apply List.mem_flatMap.mpr
    refine ⟨r,hr,?_⟩
    have hmod := List.mem_range.mpr (Nat.mod_lt n pos)
    rcases eq with rfl | rfl
    · exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,hmod,by simp⟩,rfl⟩
    · exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,hmod,by simp⟩,rfl⟩
  have present (x : G) (hx : s.mem x) : ∃ r ∈ xs, ∃ i : Int, x = zpow z i ⋆ r := by
    obtain ⟨r,hr,n,h | h⟩ := represents x hx
    · exact ⟨r,hr,n,h⟩
    · exact ⟨r,hr,-(n:Int),by simpa [zpow_neg_nat] using h⟩
  let label (x : G) := if hx : s.mem x then Classical.choose (present x hx) else 𝟙
  have spec (x) (hx : s.mem x) : label x ∈ xs ∧ ∃ i : Int, x = zpow z i ⋆ label x := by
    simpa [label,hx] using Classical.choose_spec (present x hx)
  refine ⟨⟨z,inf,xs,label,fun x hx => (spec x hx).1,?_⟩⟩
  intro x y hx hy same
  obtain ⟨i,xi⟩ := (spec x hx).2
  obtain ⟨j,yj⟩ := (spec y hy).2
  have difference : x ⋆ ι y = zpow z (i + -j) := by
    calc x ⋆ ι y = (zpow z i ⋆ label x) ⋆ ι (zpow z j ⋆ label y) :=
          (congrArg (fun g => g ⋆ ι y) xi).trans (congrArg (fun g => (zpow z i ⋆ label x) ⋆ ι g) yj)
         _ = zpow z (i + -j) := by simp [same, GroupLaw.assoc, zpow_add, inv_zpow]
  rw [difference]
  exact signed_zpow z _

theorem rank_of_vc (s : Subgroup G) (big : InfiniteSet s.mem) (vc : VirtuallyCyclic s.mem) : RankOne s := by
  obtain ⟨cover⟩ := cover_of_infinite_vc s big vc
  exact rank_one_of_cover cover

def wordSubgroup (xs : List G) : Subgroup G :=
  ⟨Generated xs,.one,fun a b => .mul a b,fun a => .inv a⟩

theorem lines_of_local_vc (small : ∀ a : G, InfiniteOrder a → LocallyVC (commensurator a)) : LocalLines G := by
  apply local_lines_of_rank_one
  intro a g inf eg
  let s := wordSubgroup [a,g]
  have sa : s.mem a := Generated.letter (by simp)
  have sg : s.mem g := Generated.letter (by simp)
  refine ⟨s,sa,sg,rank_of_vc s (infinite_set_of_order s sa inf) (small a inf [a,g] ?_)⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact e_refl _
  · obtain rfl := List.mem_singleton.mp h
    exact eg

end TreeAdjoiningLanguages.HeadVirtuallyCyclic
