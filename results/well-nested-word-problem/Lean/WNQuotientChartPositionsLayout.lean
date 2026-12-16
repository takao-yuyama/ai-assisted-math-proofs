import WNQuotientChartPositionsRuns

/-! The actual terminal layout is the expansion of a slot tape. Its
permutation with the full tree inventory holds before expanding the
tokens, and thus also accounts for empty slots. -/
namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.LinearPorts (Linear)
variable {N T A B:Type} {G:Grammar T N}

private theorem widths (addr:Address) (i:ℕ) (ts:List (Tree G)) :
    List.Forall₂ (fun A (w:Tuple (Run T)) => w.length=G.arity A)
      (ts.map (fun t => (payload t).root)) (traceList addr i ts) := by
  induction ts generalizing i with
  | nil => exact .nil
  | cons t ts ih => exact .cons (trace_arity _ _) (ih _)

theorem permutation (addr:Address) (t:Tree G) (valid:Valid t) (lin:∀p∈pieces t,Linear p) :
    (trace addr t).flatten.Perm (inventory addr t) := by
  match t with
  | .node p cs =>
    cases valid with | node _ _ names _ lower =>
      have descend (x) (mem:x∈cs) (i:ℕ) : (trace (i::addr) x).flatten.Perm (inventory (i::addr) x) :=
        permutation _ _ (lower _ mem) (fun r hr => lin r (by
          apply List.mem_cons_of_mem
          rw [forest_flat]; exact List.mem_flatMap.mpr ⟨_,mem,hr⟩))
      have children (fs:List (Tree G)) (sub:∀x∈fs,x∈cs) (i:ℕ) :
          (traceList addr i fs).flatten.flatten.Perm (inventoryList addr i fs) := by
        induction fs generalizing i with
        | nil => rfl
        | cons x fs ih =>
          change ((trace (i::addr) x++(traceList addr (i+1) fs).flatten).flatten).Perm _
          rw [List.flatten_append]
          exact (descend x (sub _ (by simp)) i).append (ih (fun u hu => sub _ (by simp [hu])) _)
      exact (row_perm addr p _ (lin _ (by simp [pieces])) (names ▸ widths addr 0 cs)).trans
        ((children cs (fun _ h=>h) 0).append_left _)
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem mem; simp_wf; omega

def bind (f:A→List B) (v:Tuple A) := v.map (List.flatMap f)

private theorem bind_rows (f:A→List B) (atSlot:ℕ→List A) (args:List (Tuple A)) (o:ℕ) (sh:List (List Variable)) :
    bind f (assembleRows atSlot args o sh)=assembleRows (fun i => (atSlot i).flatMap f) (args.map (bind f)) o sh := by
  have var (v:Variable) : (evalSymbol args (.inr v)).flatMap f=evalSymbol (args.map (bind f)) (.inr v) := by
    obtain ⟨i,j⟩ := v
    change ((args.getD i []).getD j []).flatMap f=((args.map (bind f)).getD i []).getD j []
    rw [show (args.map (bind f)).getD i []=bind f (args.getD i []) from WNPlane.getD_map _ _ _ []]
    exact (WNPlane.getD_map (List.flatMap f) _ _ []).symm
  have one (vs:List Variable) (n:ℕ) : (component atSlot args n vs).flatMap f=
      component (fun i => (atSlot i).flatMap f) (args.map (bind f)) n vs := by
    induction vs generalizing n with
    | nil => rfl
    | cons v vs ih => simp only [component,List.flatMap_append,var,ih]
  induction sh generalizing o with
  | nil => rfl
  | cons vs more ih => exact congrArg₂ List.cons (one vs o) (ih _)

def expand (r:Run T) := stamp r.1 r.2.1 0 r.2.2

theorem expanded (addr:Address) (t:Tree G) : bind expand (trace addr t)=paint addr t := by
  match t with
  | .node p cs =>
    have descend (x) (mem:x∈cs) (i:ℕ) : bind expand (trace (i::addr) x)=paint (i::addr) x := expanded _ _
    have children (fs:List (Tree G)) (sub:∀x∈fs,x∈cs) (i:ℕ) :
        (traceList addr i fs).map (bind expand)=paintList addr i fs := by
      induction fs generalizing i with
      | nil => rfl
      | cons x fs ih => exact congrArg₂ List.cons (descend x (sub _ (by simp)) i) (ih (fun u hu => sub _ (by simp [hu])) _)
    change bind _ (assembleRows _ _ _ _) = assembleRows _ _ _ _
    rw [bind_rows,children cs (fun _ h=>h)]
    simp [atom,expand]
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem mem; simp_wf; omega

#print axioms permutation
#print axioms expanded
end WellNestedWordProblem.Quotient.ChartPositions
