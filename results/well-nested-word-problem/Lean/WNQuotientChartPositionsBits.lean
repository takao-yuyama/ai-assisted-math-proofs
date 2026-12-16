import WNQuotientChartPositions
import WNQuotientTouchedRows

/-! Bit masks as finite sets of physical word positions. -/
namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG
variable {A:Type}

def spots (o:ℕ) : List Bool→Finset ℕ
  | [] => ∅
  | b::w => if b then insert o (spots (o+1) w) else spots (o+1) w

theorem lower_spot (o:ℕ) (w:List Bool) (i:ℕ) (h:i∈spots o w) : o≤i := by
  induction w generalizing o with
  | nil => cases h
  | cons b w ih =>
    cases b with
    | false => exact (Nat.le_succ o).trans (ih _ h)
    | true =>
      rcases Finset.mem_insert.mp h with rfl|rest
      · exact le_rfl
      · exact (Nat.le_succ o).trans (ih _ rest)

theorem outside (o:ℕ) (w:List Bool) : o∉spots (o+1) w := fun h => (Nat.not_succ_le_self o) (lower_spot _ _ _ h)

theorem spots_card (o:ℕ) (f:A→Bool) (w:List A) :
    (spots o (w.map f)).card=MCFG.value (fun x => if f x then 1 else 0) w := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    cases h:f a <;> simp only [List.map_cons,spots,h,Bool.false_eq_true,ite_false,ite_true,MCFG.value_cons,
      Nat.zero_add,Finset.card_insert_of_notMem (outside o (w.map f)),ih,Nat.add_comm]

theorem spots_append (o:ℕ) (l r:List Bool) : spots o (l++r)=spots o l∪spots (o+l.length) r := by
  induction l generalizing o with
  | nil => simp [spots]
  | cons b l ih =>
    have ix:o+1+l.length=o+(b::l).length := by simp; omega
    cases b <;> simp only [List.cons_append,spots,Bool.false_eq_true,ite_false,ite_true,ih,ix,Finset.insert_union]

theorem spots_const (o n:ℕ) (b:Bool) : spots o (List.replicate n b)=if b then Finset.Ico o (o+n) else ∅ := by
  induction n generalizing o with
  | zero => simp [spots]
  | succ n ih =>
    rw [List.replicate_succ,spots,ih]
    cases b with
    | false => rfl
    | true =>
      simp only [ite_true]
      ext i
      simp [Finset.mem_Ico]
      omega

theorem spots_and (o:ℕ) (f g:A→Bool) (w:List A) :
    spots o (w.map f)∩spots o (w.map g)=spots o (w.map (fun a => f a && g a)) := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih =>
    ext i
    have hx := outside o (w.map f)
    have hy := outside o (w.map g)
    have hz := outside o (w.map (fun a=>f a && g a))
    have lower := Finset.ext_iff.mp (ih (o+1)) i
    cases h:f a <;> cases k:g a <;> simp [spots,h,k] at * <;> grind

theorem sites_get (o:ℕ) (w:List Bool) (i:ℕ) : o+i∈spots o w ↔ w.getD i false=true := by
  induction w generalizing o i with
  | nil => simp [spots,List.getD]
  | cons b w ih =>
    cases i with
    | zero => cases b <;> simp [spots,outside,List.getD]
    | succ i =>
      have index:o+(i+1)=o+1+i := by omega
      cases b <;> simp [spots,index,ih,List.getD]; omega

#print axioms spots_card
#print axioms sites_get
end WellNestedWordProblem.Quotient.ChartPositions
