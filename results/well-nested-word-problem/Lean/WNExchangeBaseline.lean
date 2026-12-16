import WNExchangeBox
import WNExchangeAtoms

/-! A common fixed baseline for the all-subproducts test. The original law
of auxiliary coefficients stays independent of every alternative block. -/
namespace WellNestedWordProblem.Exchange.Baseline
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Atoms
open scoped Classical
variable {T H : Type} [Fintype T] [Fintype H]

noncomputable def indicator (P : Prop) : ℝ := if P then 1 else 0

def Every : List (T×T) → (List T → Prop) → Prop
  | [], E => E []
  | p::ps, E => Every ps (fun ys => E (p.1::ys) ∧ E (p.2::ys))

def select : List (T×T) → List Bool → List T
  | [],_ => []
  | p::ps,[] => p.1::select ps []
  | p::ps,b::bs => (if b then p.2 else p.1)::select ps bs

omit [Fintype T] in
theorem at_choice (ps : List (T×T)) (E : List T→Prop) (all : Every ps E) (bits : List Bool) : E (select ps bits) := by
  induction ps generalizing E bits with
  | nil => exact all
  | cons p ps ih =>
    cases bits with
    | nil => exact (ih _ all []).1
    | cons b bs => cases b <;> first | exact (ih _ all bs).1 | exact (ih _ all bs).2

private theorem both (p q : Prop) : indicator (p∧q)=indicator p * indicator q := by
  by_cases a : p <;> by_cases b : q <;> simp [indicator,a,b]

theorem pairs (ws : List (Law T)) (h : Law H) (E : H→List T→Prop) :
    cube ws h (fun z ys => indicator (E z ys)) =
    sample (ws.map (fun w => w.prod w)) (fun ps => h.avg (fun z => indicator (Every ps (E z)))) := by
  induction ws generalizing H with
  | nil => rfl
  | cons w ws ih =>
    let E' (p : H×(T×T)) (ys : List T) := E p.1 (p.2.1::ys) ∧ E p.1 (p.2.2::ys)
    change cube ws _ _ = (w.prod w).avg _
    rw [show (fun (p : H×(T×T)) ys => indicator (E p.1 (p.2.1::ys))*indicator (E p.1 (p.2.2::ys))) =
      (fun p ys => indicator (E' p ys)) from funext (fun p => funext (fun ys => (both _ _).symm)),ih]
    rw [move]
    congr 1; funext ps
    rw [avg_prod]
    exact mean_swap ..

theorem split (ws : List (Law T)) (f : List (T×T)→ℝ) :
    sample (ws.map (fun w => w.prod w)) f = sample ws (fun xs => sample ws (fun ys => f (xs.zip ys))) := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    change (w.prod w).avg (fun p => sample _ (fun ps => f (p::ps))) = w.avg _
    rw [avg_prod]
    congr 1; funext a
    simp_rw [ih]
    rw [move]
    congr 1

private theorem top (ws : List (Law T)) (f : List T→ℝ) :
    ∃ xs, xs.length=ws.length ∧ sample ws f ≤ f xs := by
  classical
  induction ws generalizing f with
  | nil => exact ⟨[],rfl,le_rfl⟩
  | cons w ws ih =>
    have ne : Nonempty T := by by_contra! h; have := h; simpa using w.total
    obtain ⟨a,_,max⟩ := Finset.exists_max_image Finset.univ (fun a => sample ws (fun xs => f (a::xs))) Finset.univ_nonempty
    obtain ⟨xs,len,hi⟩ := ih (fun xs => f (a::xs))
    exact ⟨a::xs,by simp [len],(chance_bound w _ (fun b => max b (Finset.mem_univ _))).trans hi⟩

theorem fixed_baseline (ws : List (Law T)) (h : Law H) (E : H→List T→Prop) :
    ∃ base : List T, base.length=ws.length ∧
      (sample ws (fun xs => h.avg (fun z => indicator (E z xs))))^(2^ws.length) ≤
      sample ws (fun donor => h.avg (fun z => indicator (Every (base.zip donor) (E z)))) := by
  have lower := all_choices ws h (fun z ys => indicator (E z ys)) (fun _ _ => by unfold indicator; split <;> norm_num)
  rw [pairs,split] at lower
  obtain ⟨base,len,max⟩ := top ws _
  exact ⟨base,len,lower.trans max⟩

#print axioms fixed_baseline
end WellNestedWordProblem.Exchange.Baseline
