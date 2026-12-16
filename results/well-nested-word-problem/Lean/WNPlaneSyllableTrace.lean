import WNPlaneSyllableSpans
import Mathlib.Data.List.Chain

/-! Endpoint summaries of monotone words. A separate empty summary
allows empty variables to be replaced at any state. State zero is
reserved for the empty summary in the binary-tree annotation. -/
namespace WNPlane.SyllableTrace
open SyllableSpans
variable {A B : Type}

inductive Trace
  | empty
  | interval (first last : ℕ)
  | bad
  deriving DecidableEq, Inhabited

def join : Trace→Trace→Trace
  | .empty,b => b
  | a,.empty => a
  | .interval a b,.interval c d => if b=c then .interval a d else .bad
  | _,_ => .bad

@[simp] theorem join_empty (s : Trace) : join s .empty=s := by cases s <;> rfl
@[simp] theorem join_bad (s : Trace) : join s .bad=.bad := by cases s <;> rfl
@[simp] theorem bad_join (s : Trace) : join .bad s=.bad := by cases s <;> rfl

theorem join_assoc (a b c : Trace) : join (join a b) c=join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join] <;> split_ifs <;> simp_all

def summarize (xs : List Trace) : Trace := xs.foldr join .empty

@[simp] theorem sum_nil : summarize []=.empty := rfl
@[simp] theorem sum_cons (t : Trace) (ts : List Trace) : summarize (t::ts)=join t (summarize ts) := rfl

theorem sum_append (p q : List Trace) : summarize (p++q)=join (summarize p) (summarize q) := by
  induction p with | nil => rfl | cons a p ih => simp [ih,join_assoc]

theorem sum_flat (rows : List (List Trace)) : summarize rows.flatten=summarize (rows.map summarize) := by
  induction rows with | nil => rfl | cons a rows ih => simp [sum_append,ih]

def mark : Trace→Span
  | .empty => (0,0)
  | .interval a b => (a+1,b+1)
  | .bad => (0,1)

theorem mark_injective : Function.Injective mark := by
  intro s t h; cases s <;> cases t <;> simp_all [mark]

def Valid : Trace→Prop
  | .empty => True
  | .bad => False
  | .interval a b => a≤b

private theorem good_pieces (xs : List Trace) (ok : summarize xs≠.bad) : ∀s∈xs,s≠.bad := by
  intro s hs bad
  obtain ⟨p,q,e⟩ := List.append_of_mem hs
  apply ok
  simp [e,bad,sum_append]

def actual (xs : List Trace) := (xs.filter (· ≠ .empty)).map mark

@[simp] theorem actual_interval (i j : ℕ) (xs : List Trace) :
    actual (.interval i j::xs)=(i+1,j+1)::actual xs := rfl

theorem empty_parts (xs : List Trace) (empty : summarize xs=.empty) : actual xs=[] := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases s with
    | empty => simpa [actual] using ih (by simpa [join] using empty)
    | bad => simp at empty
    | interval a b =>
      cases h : summarize xs <;> simp [h,join] at empty
      split at empty <;> contradiction

theorem interval_layout (xs : List Trace) (good : ∀s∈xs,Valid s) {a b : ℕ} (val : summarize xs=.interval a b) :
    Layout (a+1) (b+1) (actual xs) := by
  induction xs generalizing a b with
  | nil => contradiction
  | cons s xs ih =>
    have rest := fun v hv => good v (List.mem_cons_of_mem _ hv)
    cases s with
    | empty =>
      apply (show actual (.empty::xs)=actual xs from by simp [actual]) ▸ ih rest
      simpa [join] using val
    | bad => simp at val
    | interval i j =>
      have ij : i≤j := good _ List.mem_cons_self
      cases e : summarize xs with
      | bad => simp [e] at val
      | empty =>
        simp only [sum_cons,e,join_empty,Trace.interval.injEq] at val
        obtain ⟨rfl,rfl⟩ := val
        have h := empty_parts xs e
        rw [actual_interval,h]; exact .cons (by omega) (.nil _)
      | interval k l =>
        simp only [sum_cons,e,join] at val
        split at val
        next eq =>
          obtain rfl := eq
          cases val
          have tail := ih rest e
          rw [actual_interval]
          exact .cons (by omega) tail
        next => contradiction

theorem row_layout (xs : List Trace) (good : ∀s∈xs,Valid s) (readable : summarize xs≠.bad) :
    Layout (mark (summarize xs)).1 (mark (summarize xs)).2 (actual xs) := by
  cases eq : summarize xs with
  | bad => contradiction
  | interval a b => exact interval_layout xs good eq
  | empty => rw [empty_parts xs eq]; exact .nil _

theorem valid_concat {a b : Trace} (ha : Valid a) (hb : Valid b) (ok : join a b≠.bad) :
    Valid (join a b) := by
  cases a <;> cases b <;> simp_all [join,Valid]
  omega

theorem valid_sum (xs : List Trace) (data : ∀s∈xs,s≠.bad→Valid s)
    (ok : summarize xs≠.bad) : Valid (summarize xs) := by
  induction xs with
  | nil => trivial
  | cons a l ih =>
    have first : Valid a := data a List.mem_cons_self (good_pieces _ ok _ List.mem_cons_self)
    have rest : summarize l≠.bad := fun e => ok (by rw [sum_cons,e,join_bad])
    exact valid_concat first (ih (fun s h => data s (List.mem_cons_of_mem _ h)) rest) ok

theorem all_pieces {xs : List Trace} (good : ∀x∈xs,x≠.bad→Valid x) (readable : summarize xs≠.bad) :
    ∀x∈xs,Valid x := by intro x hx; exact good x hx (good_pieces xs readable x hx)

#print axioms row_layout
end WNPlane.SyllableTrace
