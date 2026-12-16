import WNSurfaceGraphCoverWords
import WNSurfaceGraphSheetOrbits
import Mathlib.Logic.Equiv.Fin.Basic
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
variable {X Q:Type} [Group Q] (π:FreeGroup X→*Q)

def repeatWord (w:Word X) : ℕ→Word X
  | 0=>[]
  | k+1=>repeatWord w k++w

theorem repeat_length (w:Word X) (n:ℕ) : (repeatWord w n).length=n*w.length := by
  induction n with | zero=>simp [repeatWord] | succ n ih=>simp [repeatWord,ih,Nat.succ_mul]

theorem repeat_value {L:Type} [Group L] (f:X→L) (w:Word X) (n:ℕ) :
    value f (repeatWord w n)=value f w^n := by
  induction n with | zero=>simp [repeatWord] | succ n ih=>simp [repeatWord,ih,pow_succ]

theorem walk_append (q:Q) (u v:Word X) :
    walk π q (u++v)=walk π q u++walk π (after π q u) v := by
  induction u generalizing q with
  | nil=>simp [walk,after]
  | cons a u ih=>
    simp only [List.cons_append,walk,ih,List.cons.injEq,true_and]
    rw [show a::u=[a]++u from rfl,after_append]

noncomputable def orbitWord (w:Word X) (c:Components (π (value FreeGroup.of w))) :=
  walk π (baseSheet c) (repeatWord w (orderOf (π (value FreeGroup.of w))))

theorem orbit_value (t:Tree π) (root:t.tree.root=1) (w:Word X) (c:Components (π (value FreeGroup.of w))) :
    ((basis π t root) (value FreeGroup.of (collapse π t (orbitWord π w c)))).val=
      path π t (baseSheet c) * value FreeGroup.of w ^ orderOf (π (value FreeGroup.of w)) * (path π t (baseSheet c))⁻¹ := by
  simp [orbitWord,read_collapsed π t root,after,repeat_value,pow_orderOf_eq_one]

theorem get_lap (w:Word X) (q:Q) (n:ℕ) (k:Fin n) (i:Fin w.length) :
    (walk π q (repeatWord w n))[k.val*w.length+i.val]'(by
        rw [walk_length,repeat_length]; nlinarith [k.isLt,i.isLt])=
      (walk π ((π (value FreeGroup.of w)^k.val)⁻¹*q) w)[i.val]'(by simpa using i.isLt) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    simp only [repeatWord,walk_append]
    by_cases h:k.val<n
    · have bound : k.val*w.length+i.val < (walk π q (repeatWord w n)).length := by
        rw [walk_length,repeat_length]; nlinarith [i.isLt]
      rw [List.getElem_append_left bound]
      exact ih ⟨k.val,h⟩
    · have hk : k.val=n := by have smaller:=k.isLt; omega
      have bound : (walk π q (repeatWord w n)).length≤k.val*w.length+i.val := by
        rw [walk_length,repeat_length,hk]; omega
      rw [List.getElem_append_right bound]
      simp [after,repeat_value,repeat_length,hk]

/-- Every traversal of each base letter in each boundary lift starts at
the sheet given by its cyclic coset, lap index and the preceding letters. -/
theorem orbit_get [Finite Q] (w:Word X) (c:Components (π (value FreeGroup.of w)))
    (k:Fin (orderOf (π (value FreeGroup.of w)))) (i:Fin w.length) :
    (orbitWord π w c)[k.val*w.length+i.val]'(by
      rw [orbitWord,walk_length,repeat_length]; nlinarith [k.isLt,i.isLt]) =
      physical π (after π (positions _ (c,k)) (w.take i.val)) (w.get i) := by
  exact (get_lap π w (baseSheet c) _ k i).trans (by rw [walk_get,sheet_at]; rfl)

#print axioms orbit_value
#print axioms orbit_get
end WellNestedWordProblem.SurfaceGraph.Schreier
