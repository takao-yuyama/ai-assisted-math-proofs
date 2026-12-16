import WNPlaneSyllableTrace

/-! Component layouts at a rule node. Empty words use the reserved
zero position. The dummy component at that position absorbs all empty
slots on each binary expansion. -/
namespace WNPlane.SyllableTrace
open SyllableSpans

def pack (xs : List Trace) : List Span := (0,0)::xs.map mark

private theorem actual_append (l r : List Trace) : actual (l++r)=actual l++actual r := by
  simp [actual,List.filter_append]
private theorem flatten_actual (rows : List (List Trace)) : (rows.map actual).flatten=actual rows.flatten := by
  induction rows with | nil => rfl | cons a rows ih => simp [ih,actual_append]

private theorem zeros (xs : List Trace) : ∃n:ℕ, (List.replicate n (0,0)++actual xs).Perm (xs.map mark) := by
  induction xs with
  | nil => exact ⟨0,.nil⟩
  | cons t xs ih =>
    obtain ⟨n,v⟩ := ih
    cases t with
    | empty => refine ⟨n+1,?_⟩; simpa [List.replicate_succ,actual,mark] using v.cons (0,0)
    | bad =>
      refine ⟨n,List.perm_iff_count.mpr (fun s => ?_)⟩
      have eq := List.perm_iff_count.mp v s
      change (List.replicate n (0,0)++(0,1)::actual xs).count s=((0,1)::xs.map mark).count s
      simp only [List.count_append,List.count_cons] at eq ⊢
      split <;> omega
    | interval a b =>
      refine ⟨n,List.perm_iff_count.mpr (fun s => ?_)⟩
      have eq := List.perm_iff_count.mp v s
      change (List.replicate n (0,0)++(a+1,b+1)::actual xs).count s=((a+1,b+1)::xs.map mark).count s
      simp only [List.count_append,List.count_cons] at eq ⊢
      split <;> omega

private theorem dummy (n : ℕ) : Layout 0 0 (List.replicate n (0,0)) := by
  induction n with | zero => exact .nil _ | succ n ih => rw [List.replicate_succ]; exact .cons (by rfl) ih

private theorem folded (rows : List (List Trace)) (good : ∀r∈rows,∀s∈r,Valid s)
    (ok : ∀r∈rows,summarize r≠.bad) :
    Rows ((rows.map summarize).map mark) (rows.map actual) := by
  induction rows with
  | nil => exact .nil
  | cons r rows ih =>
    exact .cons (row_layout r (good _ List.mem_cons_self) (ok _ List.mem_cons_self)) (ih (fun q h => good q (List.mem_cons_of_mem _ h)) (fun q h => ok q (List.mem_cons_of_mem _ h)))

theorem realization (rows : List (List Trace)) (left right : List Trace) (perm : rows.flatten.Perm (left++right))
    (good : ∀r∈rows,∀s∈r,Valid s) (ok : ∀r∈rows,summarize r≠.bad) :
    ∃out,Rows (pack (rows.map summarize)) out ∧ out.flatten.Perm (pack left++pack right) := by
  obtain ⟨n,split⟩ := zeros rows.flatten
  let out := List.replicate (n+2) (0,0)::rows.map actual
  refine ⟨out,.cons (dummy _) (folded rows good ok),List.perm_iff_count.mpr ?_⟩
  intro s
  have h := List.perm_iff_count.mp (split.trans (perm.map mark)) s
  simp only [List.count_append,List.map_append] at h
  simp only [out,List.flatten_cons,flatten_actual,pack,List.cons_append,List.count_cons,List.count_append,List.replicate_succ]
  split <;> omega

theorem binary_layout (rows : List (List Trace)) (left right : List Trace) (perm : rows.flatten.Perm (left++right))
    (good : ∀r∈rows,∀s∈r,Valid s) (ok : ∀r∈rows,summarize r≠.bad) :
    amount weight (pack left)+amount weight (pack right)=amount weight (pack (rows.map summarize)) ∧
    (amount weight (pack left)=amount weight (pack (rows.map summarize)) →
      Nonempty (Child (pack (rows.map summarize)) (pack left))) ∧
    (amount weight (pack right)=amount weight (pack (rows.map summarize)) →
      Nonempty (Child (pack (rows.map summarize)) (pack right))) := by
  obtain ⟨out,h,p⟩ := realization rows left right perm good ok
  refine ⟨?_,fun e => ⟨childOfEqual h p e.symm⟩,
    fun e => ⟨childOfEqual h (p.trans List.perm_append_comm) e.symm⟩⟩
  rw [h.mass]
  have v := (p.map weight).sum_eq
  simpa [amount] using v.symm

#print axioms binary_layout
end WNPlane.SyllableTrace
