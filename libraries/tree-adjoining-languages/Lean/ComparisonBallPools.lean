import ComparisonTableWords

namespace TreeAdjoiningLanguages.ComparisonBallPools

open MullerSchupp.GroupComparisons MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.ComparisonTableWords
open MullerSchupp.ParentCosets (Subgroup)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def InBall (ev : T → G) (L : Nat) (x : G) := ∃ w : List T, read ev w = x ∧ w.length ≤ L

private theorem flattened_bound {I X : Type} (keys : List I) (part : I → List X) (n : Nat)
    (h : ∀ k ∈ keys, (part k).length ≤ n) : (keys.flatMap part).length ≤ keys.length*n := by
  induction keys with
  | nil => simp
  | cons k keys ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have hk := h k (by simp)
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem k hj))
    omega

private theorem long_slice {X : Type} (xs : List X) (distinct : xs.Nodup) (key : X → Nat)
    (L n : Nat) (bounded : ∀ x ∈ xs, key x ≤ L) (large : (L+1)*n < xs.length) :
    ∃ k ≤ L, n < (xs.filter fun x => key x == k).length := by
  classical
  let parts := fun k => xs.filter fun x => key x == k
  let keys := List.range (L+1)
  have cover : xs ⊆ keys.flatMap parts := by
    intro x hx
    exact List.mem_flatMap.mpr ⟨key x,List.mem_range.mpr (by have := bounded x hx; omega),
      List.mem_filter.mpr ⟨hx,by simp⟩⟩
  apply Classical.byContradiction
  intro no
  have narrow : ∀ k ∈ keys, (parts k).length ≤ n := by
    intro k hk
    have hk' := List.mem_range.mp hk
    exact Nat.le_of_not_gt fun h => no ⟨k,by omega,h⟩
  have total := Nat.le_trans (distinct.length_le_of_subset cover) (flattened_bound keys parts n narrow)
  simp [keys] at total
  omega

private theorem untranslate (x y : G) : (x ⋆ ι y) ⋆ y = x := by simp [GroupLaw.assoc]

theorem pool_of_ball (sym : Symmetric ev) (H : Subgroup G) (xs : List G) (L n : Nat)
    (distinct : xs.Nodup) (ball : ∀ x ∈ xs, H.mem x ∧ InBall ev L x)
    (large : (L+1)*n < xs.length) :
    ∃ P : Pool ev H, n < P.values.length ∧ P.width ≤ 2*L := by
  classical
  let word (x : G) : List T := if h : x ∈ xs then ((ball x h).2).choose else []
  have spec (x : G) (hx : x ∈ xs) : read ev (word x) = x ∧ (word x).length ≤ L := by
    simpa [word,hx] using ((ball x hx).2).choose_spec
  obtain ⟨k,hk,size⟩ := long_slice xs distinct (fun x => (word x).length) L n
    (fun x hx => (spec x hx).2) large
  let slice := xs.filter fun x => (word x).length == k
  change n < slice.length at size
  obtain ⟨base,hbase⟩ := List.exists_mem_of_ne_nil slice (by intro e; simp [e] at size)
  have inOrig {x} (hx : x ∈ slice) : x ∈ xs := (List.mem_filter.mp hx).1
  have atLen {x} (hx : x ∈ slice) : (word x).length = k := eq_of_beq (List.mem_filter.mp hx).2
  have hb := (ball base (inOrig hbase)).1
  have idB := (spec base (inOrig hbase)).1
  let shift (x : G) := x ⋆ ι base
  let values := slice.map shift
  have nd : values.Nodup :=
    List.pairwise_map.mpr (((List.filter_sublist).nodup distinct).imp (fun {a b} hn eq => hn (by
      have e := congrArg (fun x => x ⋆ base) eq
      simpa [shift,untranslate] using e)))
  have words (x : G) (hx : x ∈ values) : x ⋆ base ∈ slice := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    simpa [shift,untranslate] using hg
  let zero := word base ++ sym.inverseWord (word base)
  let rep := fun x => word (x ⋆ base) ++ sym.inverseWord (word base)
  let P : Pool ev H := {
    values := values, distinct := nd
    inside := by
      intro x hx
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      exact H.mul (ball g (inOrig hg)).1 (H.inv hb)
    width := k+k, zero := zero, rep := rep
    zero_length := by simp [zero,atLen hbase]
    zero_eval := by simp [zero]
    rep_length := by intro x hx; simp [rep,atLen (words x hx),atLen hbase]
    rep_eval := by
      intro x hx
      rw [show rep x = _ from rfl,read_append,sym.inverse_eval,idB,(spec _ (inOrig (words x hx))).1]
      simp [GroupLaw.assoc] }
  exact ⟨P,by simpa [P,values] using size,by dsimp [P]; omega⟩

theorem positive_width {H : Subgroup G} (P : Pool ev H) (enough : 1 < P.values.length) : 0 < P.width := by
  apply Classical.byContradiction
  intro h
  have width : P.width=0 := by omega
  have cover : P.values ⊆ [𝟙] := by
    intro x hx
    have length := P.rep_length x hx
    have empty : P.rep x = [] := List.eq_nil_of_length_eq_zero (length.trans width)
    have one := P.rep_eval x hx
    simp only [empty,read_nil] at one
    simp [← one]
  have small := P.distinct.length_le_of_subset cover
  simp at small
  omega

end TreeAdjoiningLanguages.ComparisonBallPools
