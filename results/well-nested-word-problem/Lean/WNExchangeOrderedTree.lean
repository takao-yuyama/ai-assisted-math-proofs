import WNExchangeRowOrder

/-! Number the leaves in their actual signed, left-to-right order.
This aligns the grammar grid's vertical index with the expansion tree. -/
namespace WellNestedWordProblem.Exchange.OrderedTree
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.FullTree WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.RowOrder
variable {I J : Type} {d : Nat}

def relabel (f : I→J) : Slot d I→Slot d J
  | .row i => .row (f i)
  | .left p => .left p
  | .right p => .right p
  | .coefficient p j => .coefficient p j

private theorem flip {A B : Type} (f : A→B) (w : Word A) :
    rename f (inverse w)=inverse (rename f w) := by simp [rename,inverse,List.map_map,Function.comp_def,List.map_reverse]
private theorem flip_sign {A B : Type} (f : A→B) (s : Bool) (w : Word A) :
    rename f (sign s w)=sign s (rename f w) := by cases s <;> simp [sign,flip]

theorem map_emit (f : I→J) (b : List (Fin d)→Fin d→Bool) (t : Tree d I) :
    emit b (map f t)=rename (relabel f) (emit b t) := by
  induction t generalizing b with
  | leaf i => rfl
  | node g ih =>
    have shift (j : Fin d) (w : Word (Slot d I)) :
        rename (descend j) (rename (relabel f) w)=rename (relabel f) (rename (descend j) w) := by
      simp only [rename,List.map_map]
      apply List.map_congr_left
      intro p _
      obtain ⟨p,s⟩ := p; cases p <;> rfl
    have app {A B : Type} (f : A→B) (u v : Word A) : rename f (u++v)=rename f u++rename f v := by simp [rename]
    have flat {A B C : Type} (f : A→B) (cs : List C) (w : C→Word A) :
        rename f (cs.flatMap w)=cs.flatMap (fun c => rename f (w c)) := by simp [rename,List.map_flatMap]
    simp only [map,emit,flip,app,flat,flip_sign,ih,shift]
    rfl

theorem map_rows (f : I→J) (w : Word (Slot d I)) : rows (rename (relabel f) w)=(rows w).map f := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨p,b⟩ := p
    cases p <;> simpa [rows,occurrences,rowPart,relabel,rename] using ih

theorem within_of_mem (t : Tree d I) (r : I) (mem : r∈leaves t) : Within (.leaf r) t := by
  induction t with
  | leaf a =>
    obtain rfl : r=a := by simpa [leaves] using mem
    exact .root _
  | node f ih =>
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp mem
    exact .child j (ih j h)

theorem ordered (s d : Nat) (b : List (Fin d)→Fin d→Bool) (t : Tree d (Fin (s+1)))
    (all : ∀ r, Within (.leaf r) t) (uniq : (leaves t).Nodup) :
    ∃ T : Tree d (Fin (s+1)), (∀ r, Within (.leaf r) T) ∧ rows (emit b T)=List.finRange (s+1) := by
  classical
  let rs := rows (emit b t)
  have perm := emit_perm b t
  have uniq' : rs.Nodup := perm.nodup_iff.mpr uniq
  have all' (i : Fin (s+1)) : i∈rs := perm.mem_iff.mpr (leaf_mem (all i))
  have cover : rs.toFinset=Finset.univ := by ext i; simp [all']
  have count : rs.length=s+1 := by rw [←List.toFinset_card_of_nodup uniq',cover]; simp
  let rank (r : Fin (s+1)) : Fin (s+1) := ⟨rs.idxOf r, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (all' r)) count⟩
  have ranked : rs.map rank=List.finRange (s+1) := by
    apply List.ext_getElem
    · simpa using count
    · intro i hi hi'
      apply Fin.ext
      simp only [List.getElem_map,List.getElem_finRange]
      exact uniq'.idxOf_getElem _ _
  have shape : rows (emit b (map rank t))=List.finRange (s+1) := by rw [map_emit,map_rows]; exact ranked
  refine ⟨map rank t,fun i => within_of_mem _ i ?_,shape⟩
  exact (emit_perm b (map rank t)).mem_iff.mp (shape ▸ List.mem_finRange _)

#print axioms ordered
end WellNestedWordProblem.Exchange.OrderedTree
