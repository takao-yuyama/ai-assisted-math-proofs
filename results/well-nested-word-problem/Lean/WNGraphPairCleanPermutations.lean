import WNGraphPairCyclicReduction
import Mathlib.Logic.Equiv.Fintype
namespace WellNestedWordProblem.GraphPair
variable {E T:Type} (next:Equiv.Perm T) (dir:T→Direction E)

namespace LoopCover
abbrev Over (e:E) := {t:T // (dir t).1=e}
def positiveEnd (t:T) := if (dir t).2 then t else next t
def negativeEnd (t:T) := if (dir t).2 then next t else t

def Immersed := ∀t:T,opposite (dir t)≠dir (next t)

private theorem different {e:E} (u v:Over dir e) (a:(dir u.val).2=false) (b:(dir v.val).2=true) :
    opposite (dir u.val)=dir v.val := Prod.ext (u.property.trans v.property.symm) (by simp [opposite,a,b])

theorem positive_injective (imm:Immersed next dir) (e:E) :
    Function.Injective (fun t:Over dir e=>positiveEnd next dir t.val) := by
  intro u v eq
  apply Subtype.ext
  cases a:(dir u.val).2 <;> cases b:(dir v.val).2 <;> simp [positiveEnd,a,b] at eq
  · exact eq
  · exact False.elim (imm u.val (eq.symm ▸ different dir u v a b))
  · exact False.elim (imm v.val (eq ▸ different dir v u b a))
  · exact eq

theorem negative_injective (imm:Immersed next dir) (e:E) :
    Function.Injective (fun t:Over dir e=>negativeEnd next dir t.val) := by
  intro u v eq
  apply Subtype.ext
  cases a:(dir u.val).2 <;> cases b:(dir v.val).2 <;> simp [negativeEnd,a,b] at eq
  · exact eq
  · have same := different dir u v a b
    have rev : opposite (dir v.val)=dir u.val := by rw [←same,opposite_twice]
    exact False.elim (imm v.val (eq ▸ rev))
  · have same:=different dir v u b a
    have rev : opposite (dir u.val)=dir v.val := by rw [←same,opposite_twice]
    exact False.elim (imm u.val (eq.symm ▸ rev))
  · exact eq

noncomputable def partialEdge (imm:Immersed next dir) (e:E) :
    Set.range (fun t:Over dir e=>positiveEnd next dir t.val) ≃ Set.range (fun t:Over dir e=>negativeEnd next dir t.val) :=
  (Equiv.ofInjective _ (positive_injective next dir imm e)).symm.trans
    (Equiv.ofInjective _ (negative_injective next dir imm e))

/-- Complete the disjoint union of immersed boundary circles to a
finite covering of the rose on the very same set of vertices. Each
original cyclic word is an embedded circle in this cover. -/
noncomputable def permutation [Finite T] (imm:Immersed next dir) (e:E) : Equiv.Perm T := by
  classical
  exact (partialEdge next dir imm e).extendSubtype

theorem follows [Finite T] (imm:Immersed next dir) (t:T) :
    permutation next dir imm (dir t).1 (positiveEnd next dir t)=negativeEnd next dir t := by
  classical
  let e:=(dir t).1
  let tag:Over dir e:=⟨t,rfl⟩
  let f:=Equiv.ofInjective _ (positive_injective next dir imm e)
  have eq := (partialEdge next dir imm e).extendSubtype_apply_of_mem (positiveEnd next dir t) (show _ from (f tag).property)
  refine eq.trans ?_
  change ((Equiv.ofInjective _ (negative_injective next dir imm e)) (f.symm (f tag))).val=_
  rw [Equiv.symm_apply_apply]; rfl

theorem reads [Finite T] (imm:Immersed next dir) (t:T) :
    (if (dir t).2 then permutation next dir imm (dir t).1 else (permutation next dir imm (dir t).1).symm) t=next t := by
  have eq:=follows next dir imm t
  cases b:(dir t).2
  · simpa only [b,Bool.false_eq_true,ite_false] using (permutation next dir imm (dir t).1).symm_apply_eq.mpr
      (by simpa [positiveEnd,negativeEnd,b] using eq.symm)
  · simpa [positiveEnd,negativeEnd,b] using eq

end LoopCover
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.LoopCover.reads
