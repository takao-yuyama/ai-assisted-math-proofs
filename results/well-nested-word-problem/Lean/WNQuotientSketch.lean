import WNQuotientRouting

/-! A component-routing tree. Null children remember only their rank.
Once positive children with no branching have been contracted, every
remaining internal vertex has at least two positive children. -/
namespace WellNestedWordProblem.Quotient.Sketch
open WellNestedMCFG WellNestedWordProblem.Quotient.Routing
variable {X : Type}

inductive Plan where
  | blank (n : Nat)
  | tip (layout : Shape)
  | fork (layout : Shape) (kids : List Plan)
deriving Inhabited

def layout : Plan→Shape
  | .blank n => List.replicate n []
  | .tip s | .fork s _ => s

def live : Plan→Bool | .blank _ => false | _ => true

mutual
def span : Plan→Nat | .blank _ => 0 | .tip _ => 1 | .fork _ cs => spans cs
def spans : List Plan→Nat | []=>0 | p::ps=>span p+spans ps
end

mutual
def evaluate (args : List (Tuple X)) : Plan→Tuple X
  | .blank n => List.replicate n []
  | .tip s => run [args.getD 0 []] s
  | .fork s cs => run (evaluateKids args cs) s
def evaluateKids (args : List (Tuple X)) : List Plan→List (Tuple X)
  | [] => []
  | p::ps => evaluate (args.take (span p)) p::evaluateKids (args.drop (span p)) ps
end

def sources (args : List (Tuple X)) : Plan→List (Tuple X)
  | .blank _ => []
  | .tip _ => [args.getD 0 []]
  | .fork _ cs => evaluateKids args cs

theorem unfold_live (args : List (Tuple X)) (p : Plan) (pos : live p) :
    evaluate args p=run (sources args p) (layout p) := by cases p <;> simp_all [evaluate,layout,sources,live]

theorem evalKids_append (args : List (Tuple X)) (ps qs : List Plan) :
    evaluateKids args (ps++qs)=evaluateKids args ps++evaluateKids (args.drop (spans ps)) qs := by
  induction ps generalizing args with
  | nil => simp [spans,evaluateKids]
  | cons p ps ih => simp [spans,evaluateKids,ih,List.drop_drop]

theorem evaluate_take (args : List (Tuple X)) (p : Plan) :
    evaluate (args.take (span p)) p=evaluate args p := by
  have all_ (ps : List Plan) (as : List (Tuple X)) :
      evaluateKids (as.take (spans ps)) ps=evaluateKids as ps := by
    induction ps generalizing as with
    | nil => rfl
    | cons t ps ih =>
      simp only [spans,evaluateKids,List.take_take,Nat.min_eq_left (Nat.le_add_right ..),List.drop_take,Nat.add_sub_cancel_left,ih]
  cases p with
  | blank n => rfl
  | tip s => simp [span,evaluate,List.getD]
  | fork s cs => simp [span,evaluate,all_]

def retag (s : Shape) : Plan→Plan | .blank n => .blank n | .tip _ => .tip s | .fork _ cs => .fork s cs

theorem retag_eval (as : List (Tuple X)) (p : Plan) (on : live p) (s : Shape) :
    evaluate as (retag s p)=run (sources as p) s := by cases p <;> simp_all [evaluate,sources,live,retag]

@[simp] theorem retag_span (p : Plan) (s : Shape) : span (retag s p)=span p := by cases p <;> rfl
@[simp] theorem retag_layout (p : Plan) (on : live p) (s : Shape) : layout (retag s p)=s := by cases p <;> simp_all [live,retag,layout]

theorem blank_sem (ps : List Plan) (off : ∀z∈ps,live z=false) (as bs : List (Tuple X)) :
    evaluateKids as ps=(ps.map layout).map (run bs) ∧ spans ps=0 := by
  induction ps generalizing as with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have stop := off p (by simp)
    have tail := ih (fun q h => off q (by simp [h])) as
    cases p with
    | blank n => simpa [spans,span,layout,run,evaluateKids,evaluate] using tail
    | tip | fork => simp [live] at stop

theorem exactly_one (left right : List Plan) (p : Plan) (on : live p)
    (deadL : ∀z∈left,live z=false) (deadR : ∀z∈right,live z=false) (as : List (Tuple X)) :
    evaluateKids as (left++p::right)=((left++p::right).map layout).map (run (sources as p)) := by
  have L := blank_sem left deadL as (sources as p)
  have R := blank_sem right deadR (as.drop (span p)) (sources as p)
  rw [evalKids_append,L.2,List.drop_zero]
  simp only [evaluateKids,evaluate_take,unfold_live as p on,L.1,R.1,List.map_append,List.map_cons]

theorem collapse (left right : List Plan) (p : Plan) (on : live p)
    (deadL : ∀z∈left,live z=false) (deadR : ∀z∈right,live z=false) (as : List (Tuple X)) (s : Shape) :
    evaluate as (retag (run ((left++p::right).map layout) s) p)=run (evaluateKids as (left++p::right)) s := by
  rw [retag_eval _ _ on,assoc,exactly_one _ _ _ on deadL deadR]

#print axioms collapse
end WellNestedWordProblem.Quotient.Sketch
