import WNGraphPairRayPrefixes
import WNBassCoordinates
namespace WellNestedWordProblem.GraphPair.RelativeTree
open WellNestedWordProblem.GraphPair.Whitehead MullerSchupp.GroupTree
variable {L:Type} [DecidableEq L]
def prune (g:FreeGroup L) := FreeGroup.mk g.toWord.dropLast
theorem prune_word (g:FreeGroup L) : (prune g).toWord=g.toWord.dropLast := by
  rw [prune,FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp (FreeGroup.isReduced_toWord.infix g.toWord.dropLast_prefix.isInfix)

def tree (L:Type) [DecidableEq L] : Rooted (FreeGroup L) where
  root:=1
  parent:=prune
  height:=FreeGroup.norm
  root_zero:=by simp
  zero_root _:=FreeGroup.norm_eq_zero.mp
  lower g h:=by
    have pos:0<g.toWord.length:=Nat.pos_of_ne_zero (fun eq=>h (FreeGroup.norm_eq_zero.mp eq))
    change (prune g).toWord.length+1=g.toWord.length
    rw [prune_word,List.length_dropLast]; omega

theorem one_step (g:FreeGroup L) (d:Direction L) : (tree L).Adj g (g*letter d) := by
  rcases d with ⟨e,b⟩
  have form:=FreeGroup.toWord_mul_mk_eq e b g
  rw [mk_letter] at form
  by_cases h:g.toWord.getLast?=some (e,!b)
  · rw [if_pos h] at form
    apply Or.inl
    refine ⟨?_,?_⟩
    · intro eq; change g=1 at eq; simp [eq] at h
    · exact FreeGroup.toWord_injective ((prune_word g).trans form.symm)
  · rw [if_neg h] at form
    apply Or.inr
    refine ⟨?_,?_⟩
    · intro eq; change g*letter (e,b)=1 at eq; rw [eq] at form; simpa using form
    · apply FreeGroup.toWord_injective
      rw [show (tree L).parent (g*letter (e,b))=prune _ from rfl,prune_word,form]
      simp

theorem parent_reached (g:FreeGroup L) (h:g≠1) : ∃d:Direction L,g=prune g*letter d := by
  have live:g.toWord≠[]:=fun eq=>h (FreeGroup.toWord_eq_nil_iff.mp eq)
  refine ⟨g.toWord.getLast live,?_⟩
  rw [←mk_letter,prune,FreeGroup.mul_mk,List.dropLast_append_getLast,FreeGroup.mk_toWord]

theorem edge_iff (g h:FreeGroup L) : (tree L).Adj g h ↔ ∃d:Direction L,h=g*letter d := by
  constructor
  · rintro (⟨ne,rfl⟩|⟨ne,rfl⟩)
    · obtain ⟨d,eq⟩:=parent_reached g ne
      refine ⟨opposite d,?_⟩
      rw [opposite_letter,eq_mul_inv_iff_mul_eq]; exact eq.symm
    · exact parent_reached _ ne
  · rintro ⟨d,rfl⟩; exact one_step _ _

#print axioms edge_iff
end WellNestedWordProblem.GraphPair.RelativeTree
