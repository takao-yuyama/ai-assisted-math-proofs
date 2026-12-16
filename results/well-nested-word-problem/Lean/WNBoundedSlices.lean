import WNPlaneRegular
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Pairwise

/-! Words in the slice 0*1*…(n−1)* are determined by their Parikh vector.
The recognizer remembers membership of letters and whether a descent has
already occurred; the concatenation test works for empty words as well. -/
namespace WellNestedWordProblem.BoundedSlices
open WellNestedMCFG

def blocks (x : Fin n → Nat) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (x i) i)

def unitVector (i j : Fin n) : Nat := if i=j then 1 else 0

theorem counts (w : List (Fin n)) (i : Fin n) : MCFG.value unitVector w i = w.count i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [MCFG.value_cons,Pi.add_apply,ih,List.count_cons]
    by_cases h : a=i <;> simp [unitVector,h,Nat.add_comm]

private theorem count_expanded {A : Type} [DecidableEq A] (l : List A) (nodup : l.Nodup)
    (x : A → Nat) (a : A) :
    (l.flatMap (fun i => List.replicate (x i) i)).count a = if a∈l then x a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nodup
    rw [List.flatMap_cons,List.count_append,ih nd,List.count_replicate]
    by_cases h : a=b
    · subst b; simp [fresh]
    · simp [h,Ne.symm h]

theorem counts_blocks (x : Fin n → Nat) : MCFG.value unitVector (blocks x) = x := by
  funext a
  simp [counts,blocks,count_expanded _ (List.nodup_finRange _) x a,List.mem_finRange]

theorem sorted_blocks (x : Fin n → Nat) : (blocks x).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => List.pairwise_replicate_of_refl, (List.pairwise_lt_finRange n).imp ?_⟩
  intro a b hab i hi j hj
  have ai := (List.mem_replicate.mp hi).2
  have bj := (List.mem_replicate.mp hj).2
  simpa [ai,bj] using hab.le

theorem blocks_counts {w : List (Fin n)} (sorted : w.Pairwise (· ≤ ·)) :
    blocks (MCFG.value unitVector w) = w := by
  apply List.Perm.eq_of_pairwise' (sorted_blocks _) sorted (List.perm_iff_count.mpr ?_)
  intro a
  rw [← counts, counts_blocks, counts]

def summary (w : List (Fin n)) : Finset (Fin n) × Bool :=
  (w.toFinset, decide (w.Pairwise (· ≤ ·)))

theorem summary_append {n : Nat} (u u' v v' : List (Fin n))
    (eu : summary u=summary u') (ev : summary v=summary v') :
    summary (u++v) = summary (u'++v') := by
  have uSet : u.toFinset = u'.toFinset := congrArg Prod.fst eu
  have vSet : v.toFinset = v'.toFinset := congrArg Prod.fst ev
  have same (u v : List (Fin n)) (h : summary u=summary v) :
      u.Pairwise (· ≤ ·) ↔ v.Pairwise (· ≤ ·) := by
    simpa [summary] using congrArg Prod.snd h
  have uMem (a : Fin n) : a ∈ u ↔ a ∈ u' := by simpa using Finset.ext_iff.mp uSet a
  have vMem (a : Fin n) : a ∈ v ↔ a ∈ v' := by simpa using Finset.ext_iff.mp vSet a
  apply Prod.ext
  · simp [summary,uSet,vSet]
  · simp only [summary,List.pairwise_append,same u u' eu,same v v' ev,uMem,vMem]

theorem sorted_slice {L : Language (Fin n)} (h : IsWellNestedMCFL L) :
    IsWellNestedMCFL {w | w∈L ∧ w.Pairwise (· ≤ ·)} := by
  have h' := WNPlane.regular_closed h summary (@summary_append n) (fun s => s.2 = true)
  simpa [summary] using h'

theorem exponent_image (L : Language (Fin n)) :
    (MCFG.value unitVector '' {w | w∈L ∧ w.Pairwise (· ≤ ·)}) = {x | blocks x ∈ L} := by
  ext x
  constructor
  · rintro ⟨w,⟨hw,sorted⟩,rfl⟩
    change blocks (MCFG.value unitVector w) ∈ L
    rwa [blocks_counts sorted]
  · intro h
    exact ⟨_,⟨h,sorted_blocks x⟩,counts_blocks x⟩

end WellNestedWordProblem.BoundedSlices
