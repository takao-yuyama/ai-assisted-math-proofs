import WNGraphPairClopenEnds
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.List.OfFn

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E:Type} [DecidableEq E]

omit [DecidableEq E] in
theorem mk_letter (d:Direction E):FreeGroup.mk [d]=letter d := by
  rcases d with ⟨e,b⟩; cases b <;> rfl

omit [DecidableEq E] in
theorem mk_eval (w:List (Direction E)):FreeGroup.mk w=eval w := by
  induction w with
  | nil => rfl
  | cons d l ih =>
    change FreeGroup.mk ([d]++l)=letter d*eval l
    rw [←FreeGroup.mul_mk,mk_letter,ih]

namespace TreeRay
def prefixWord (r:TreeRay E) (n:ℕ):List (Direction E):=List.ofFn (fun j:Fin n=>r.letterAt j.val)
def vertex (r:TreeRay E) (n:ℕ):FreeGroup E:=FreeGroup.mk (prefixWord r n)

omit [DecidableEq E] in
theorem prefix_succ (r:TreeRay E) (n:ℕ):prefixWord r (n+1)=prefixWord r n++[r.letterAt n] := by
  simp only [prefixWord,List.ofFn_succ',List.concat_eq_append]; rfl

omit [DecidableEq E] in
theorem step (r:TreeRay E) (n:ℕ):vertex r (n+1)=vertex r n*letter (r.letterAt n) := by
  rw [vertex,prefix_succ,←FreeGroup.mul_mk,mk_letter]; rfl

theorem vertex_word (r:TreeRay E) (n:ℕ):(vertex r n).toWord=prefixWord r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step,←mk_letter,FreeGroup.toWord_mul_mk_eq,ih,prefix_succ]
    cases n with
    | zero => simp [prefixWord]
    | succ k =>
      rw [prefix_succ]
      have nr:r.letterAt k≠opposite (r.letterAt (k+1)) := by
        intro eq
        exact r.reduced k (by rw [eq,opposite_twice])
      simpa [opposite] using (show (if some (r.letterAt k)=some (opposite (r.letterAt (k+1))) then
        (prefixWord r k++[r.letterAt k]).dropLast else (prefixWord r k++[r.letterAt k]).concat (r.letterAt (k+1))) =
        (prefixWord r k++[r.letterAt k])++[r.letterAt (k+1)] by simp [nr,List.concat_eq_append])

theorem radius (r:TreeRay E) (n:ℕ):FreeGroup.norm (vertex r n)=n := by simp [FreeGroup.norm,vertex_word,prefixWord]

omit [DecidableEq E] in
theorem vertex_eq {r s:TreeRay E} {n:ℕ} (h:agree n r s):vertex r n=vertex s n := by
  apply congrArg FreeGroup.mk
  apply congrArg List.ofFn
  exact funext (fun j=>h j.val j.isLt)

/-- A cut whose changing edges are all inside the specified ball has
an eventual value on each ray, already determined by that radius. -/
theorem eventual_color (b:FreeGroup E→Bool) (N:ℕ)
    (bounded:∀x, N≤FreeGroup.norm x → ∀d,b (x*letter d)=b x) :
    (∀r:TreeRay E,∀k,N≤k → b (vertex r k)=b (vertex r N)) ∧
    (∀r s:TreeRay E,agree N r s → b (vertex r N)=b (vertex s N)) := by
  refine ⟨?_,fun r s h=>congrArg b (vertex_eq h)⟩
  intro r k hk
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [step,bounded _ (by simpa [radius] using hk),ih]

end TreeRay
end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.TreeRay.eventual_color
