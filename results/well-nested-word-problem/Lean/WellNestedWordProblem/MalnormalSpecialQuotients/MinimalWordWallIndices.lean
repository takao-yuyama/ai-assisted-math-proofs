import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallGeodesics
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalWallTranslation

/-! The physical wall of a minimal word step is injective in its
position, including when two steps are read in opposite directions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L : Type} (E : L→L→Prop)

def wordStepWall (x : Artin E) (w : Word L) (i : Fin w.length) : PhysicalWall E :=
  let d := w[i.val]'i.isLt
  ⟨d.1,QuotientGroup.mk (origin E d.1 (x*eval E (w.take i.val)) d.2)⟩

theorem minimal_word_step_walls_injective (ir : ∀ a, ¬E a a) (x : Artin E) (w : Word L)
    (short : Minimal E w) : Function.Injective (wordStepWall E x w) := by
  intro i j equal
  have distinct_order (i j : Fin w.length) (lt : i.val<j.val)
      (same : wordStepWall E x w i=wordStepWall E x w j) : False := by
    let mid := (w.drop (i.val+1)).take (j.val-(i.val+1))
    cases first : w[i.val]'i.isLt with
    | mk a s =>
      cases last : w[j.val]'j.isLt with
      | mk b t =>
        have c : (w[i.val]'i.isLt).1=(w[j.val]'j.isLt).1 := congrArg Sigma.fst same
        rw [first,last] at c
        change a=b at c
        subst b
        have head : w.take j.val = w.take i.val ++ (a,s)::mid := by
          conv => lhs; rw [show j.val=i.val+(1+(j.val-(i.val+1))) by omega]
          rw [List.take_add,List.drop_eq_getElem_cons i.isLt,first,Nat.add_comm 1]
          rfl
        have split : w=w.take i.val++((a,s)::(mid++[(a,t)]))++w.drop (j.val+1) := by
          calc
            w = w.take j.val ++ w.drop j.val := (List.take_append_drop ..).symm
            _ = _ := by
              rw [head,List.drop_eq_getElem_cons j.isLt,last]
              simp only [List.append_assoc,List.cons_append,List.nil_append]
        have minimal := minimal_subword E (w.take i.val) ((a,s)::(mid++[(a,t)]))
          (w.drop (j.val+1)) (split ▸ short)
        have eqOrigin : (QuotientGroup.mk (origin E a (x*eval E (w.take i.val)) s) : Index E a)=
            QuotientGroup.mk (origin E a (x*eval E (w.take j.val)) t) := by
          dsimp only [wordStepWall] at same
          rw [first,last] at same
          exact eq_of_heq (Sigma.mk.inj_iff.mp same).2
        rw [head,app_eval,cons_eval,←mul_assoc,←mul_assoc] at eqOrigin
        exact no_repeat E a (ir a) (x*eval E (w.take i.val)) s t mid minimal eqOrigin
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with before|same|after
  · exact (distinct_order i j before equal).elim
  · exact same
  · exact (distinct_order j i after equal.symm).elim

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.minimal_word_step_walls_injective
