import WNSurfaceGraphSchreierBasis
import WNSurfaceGraphNielsen
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
variable {X Q:Type} [Group Q] (π:FreeGroup X→*Q)

def after (q:Q) (w:Word X) : Q := (π (value FreeGroup.of w))⁻¹*q
def physical (q:Q) (a:Lit X) : Lit (Edge Q X) :=
  ((if a.2 then q else π (FreeGroup.of a.1)*q,a.1),a.2)
def walk (q:Q) : Word X→Word (Edge Q X)
  | [] => []
  | a::w => physical π q a :: walk (after π q [a]) w

@[simp] theorem walk_length (q:Q) (w:Word X) : (walk π q w).length=w.length := by
  induction w generalizing q with | nil=>rfl | cons a w ih=>simp [walk,ih]

theorem after_append (q:Q) (u v:Word X) : after π q (u++v)=after π (after π q u) v := by
  simp [after,mul_assoc]

theorem walk_get (q:Q) (w:Word X) (i:ℕ) (hi:i<w.length) :
    (walk π q w)[i]'(by simpa using hi)=physical π (after π q (w.take i)) w[i] := by
  induction w generalizing q i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp [walk,after]
    | succ i =>
      have bound : i<w.length := by simpa using hi
      change (walk π (after π q [a]) w)[i]'_=physical π (after π q ([a]++w.take i)) w[i]
      rw [after_append]; exact ih (after π q [a]) i bound

noncomputable def outside (t:Tree π) (a:Lit (Edge Q X)) : Word (Name π t) := by
  classical
  exact if h:inTree t a.1 then [] else [(⟨a.1,h⟩,a.2)]

noncomputable def collapse (t:Tree π) (w:Word (Edge Q X)) := w.flatMap (outside π t)

theorem collapse_value (t:Tree π) (w:Word (Edge Q X)) :
    value FreeGroup.of (collapse π t w)=value (symbol π t) w := by
  classical
  induction w with
  | nil => rfl
  | cons a w ih =>
    change value FreeGroup.of (outside π t a++collapse π t w)=_
    rw [val_append,ih,val_cons]
    congr 1
    by_cases h:inTree t a.1
    · cases a with | mk e s =>
        cases s <;> simp [outside,symbol,h,lit,signed]
    · simp [outside,symbol,h,lit]

theorem spelled (t:Tree π) (root:t.tree.root=1) (q:Q) (w:Word X) :
    (value (edgeLoop π t root) (walk π q w)).val =
      path π t q * value FreeGroup.of w * (path π t (after π q w))⁻¹ := by
  induction w generalizing q with
  | nil => simp [walk,after]
  | cons a w ih =>
    change (lit (edgeLoop π t root) (physical π q a) * value _ (walk π (after π q [a]) w)).val=_
    rw [Subgroup.coe_mul,ih,show a::w=[a]++w from rfl,after_append]
    cases a with | mk x b =>
      cases b <;> simp [physical,lit,signed,after,edgeLoop,reduced,path,src,dst,generator,mul_assoc]

theorem read_collapsed (t:Tree π) (root:t.tree.root=1) (q:Q) (w:Word X) :
    ((basis π t root) (value FreeGroup.of (collapse π t (walk π q w)))).val =
       path π t q * value FreeGroup.of w * (path π t (after π q w))⁻¹ := by
  change (encode π t root (value _ _)).val=_
  rw [collapse_value,←val_map]
  have eq : encode π t root∘symbol π t=edgeLoop π t root := funext (encode_symbol π t root)
  rw [eq,spelled]

#print axioms read_collapsed
end WellNestedWordProblem.SurfaceGraph.Schreier
