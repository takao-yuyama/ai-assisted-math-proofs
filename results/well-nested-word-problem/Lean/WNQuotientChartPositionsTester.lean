import WNQuotientChartPositionsRowBits
import WNQuotientRowOverlay

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.TouchedRows
open WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RepeatedRows WellNestedWordProblem.Quotient.RowOverlay
variable {U S N I:Type}

def ink : Tag U S→Bool
  | .forward _ b => b
  | _ => false

theorem vote_ink (t:Tag U S) : (if ink t then 1 else 0)=marked t := by cases t <;> rfl

private theorem prefix_length (word:I→List Bool) (len:∀i,(word i).length=l) (z:List I) :
    (z.flatMap word).length=z.length*l := by
  induction z with | nil => simp | cons x z ih => simp [len,ih,Nat.succ_mul,Nat.add_comm]

private theorem spell_row (word:I→List Bool) (len:∀i,(word i).length=l) (z:List I) (i:ℕ) (hi:i<z.length) :
    ∃pre post,z.flatMap word=pre++word z[i]++post ∧ pre.length=i*l := by
  induction z generalizing i with
  | nil => simp at hi
  | cons x z ih =>
    cases i with
    | zero => exact ⟨[],z.flatMap word,by simp,by simp⟩
    | succ i =>
      obtain ⟨pre,post,h,eq⟩ := ih i (by simpa using hi)
      exact ⟨word x++pre,post,by simp [h,List.append_assoc],by simp [eq,len,Nat.succ_mul,Nat.add_comm]⟩

def printed (word:I→List (U×Bool)) (z:Fin n→I) (gate:List S) :=
    (packed (rows word (List.ofFn z)) gate).map ink

private theorem chart_print (word:I→List (U×Bool)) (z:Fin n→I) (gate:List S) :
    ∃m, printed word z gate = (List.ofFn z).flatMap (fun i=>(word i).map Prod.snd)++List.replicate m false := by
  let us := rows word (List.ofFn z)
  refine ⟨gate.length+us.length+gate.length,?_⟩
  change (packed us gate).map ink=_
  have front : us.map Prod.snd=(List.ofFn z).flatMap (fun i=>(word i).map Prod.snd) := by simp [us,rows,List.map_flatMap]
  simp only [packed,List.map_append,List.map_map,Function.comp_def,ink,List.map_const',List.length_reverse,
    List.replicate_add,List.append_assoc,front]

theorem bits_row (word:I→List (U×Bool)) (len:∀i,(word i).length=l) (z:Fin n→I) (gate:List S) (i:Fin n) :
    slice (printed word z gate) i l=(word (z i)).map Prod.snd := by
  obtain ⟨m,masks⟩ := chart_print word z gate
  obtain ⟨pre,post,e,h⟩ := spell_row (fun j=>(word j).map Prod.snd) (by simpa using len) (List.ofFn z) i (by simpa using i.isLt)
  rw [slice,masks,e,←h]
  simp [List.append_assoc,len]

theorem bits_coverage (word:I→List (U×Bool)) (len:∀i,(word i).length=l) (z:Fin n→I) (gate:List S)
    (x:ℕ) (mem:x∈spots 0 (printed word z gate)) :
    ∃i:Fin n,x∈(equalRows n l i).sites := by
  obtain ⟨m,masks⟩ := chart_print word z gate
  rw [masks,spots_append,spots_const] at mem
  simp only [Bool.false_eq_true,ite_false,Finset.union_empty] at mem
  have hi := upper_spot _ _ _ mem
  rw [prefix_length _ (fun i=>by simpa using len i),List.length_ofFn,Nat.zero_add] at hi
  have pos : 0<l := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hi
  let j:Fin n := ⟨x/l,(Nat.div_lt_iff_lt_mul pos).mpr hi⟩
  exact ⟨j,Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self ..,by simpa only [equalRows,j,Nat.succ_mul] using Nat.lt_div_mul_add (a:=x) pos⟩⟩

theorem width_le (word:I→List (U×Bool)) (len:∀i,(word i).length=l) (z:Fin n→I) (gate:List S) :
    n*l≤(printed word z gate).length := by
  obtain ⟨m,masks⟩ := chart_print word z gate
  rw [masks,List.length_append,prefix_length _ (fun i=>by simpa using len i),List.length_ofFn]
  omega

#print axioms bits_row
#print axioms bits_coverage
end WellNestedWordProblem.Quotient.ChartPositions
