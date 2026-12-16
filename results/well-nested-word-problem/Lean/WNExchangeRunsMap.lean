import WNExchangeOriginalSwitches
import WNExchangeCornerNode

/-! Parsing commutes with changing the coefficient sample space. Hence
prefixes, skipped slots, and selected letters are literal functions of the
original outside variable, even after grammar cuts and resampling. -/
namespace WellNestedWordProblem.Exchange.RunsMap
open WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.OriginalSwitches
variable {A B C : Type}

def letter (f : A→B) (p : Letter A) : Letter B := (f p.1,p.2)
def pick (f : A→B) (p : Pick A) : Pick B := (letter f p.1,p.2.map (letter f))
def job (f : A→B) (p : Job A) : Job B := (f p.1,p.2)
def map (f : A→B) (r : Runs A) : Runs B := ⟨r.pre.map (letter f),r.picks.map (pick f)⟩

theorem parse_map (f : A→B) (xs : List (Job A)) : parse (xs.map (job f))=map f (parse xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨c,b,j⟩ := x; cases j <;> simp [parse,map,job,letter,pick,ih]

theorem all_miss (pre : List (Letter A)) (js : List (Job A)) :
    parse (pre.map miss++js)=⟨pre++(parse js).pre,(parse js).picks⟩ := by
  induction pre with
  | nil => simp
  | cons x xs ih => simp [parse,miss,ih]

theorem parse_flatten (r : Runs A) : parse (flatten r)=r := by
  obtain ⟨pre,ps⟩ := r
  have parsed (xs : List (Pick A)) : parse (xs.flatMap (fun z => hit z.1::z.2.map miss))=⟨[],xs⟩ := by
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      change Runs.mk [] ((z.1,(parse (z.2.map miss++xs.flatMap (fun z => hit z.1 ::z.2.map miss))).pre) ::
        (parse (z.2.map miss++xs.flatMap (fun z => hit z.1::z.2.map miss))).picks)=_
      rw [all_miss,ih]
      simp
  simp [flatten,all_miss,parsed]

theorem descends (f : A→B) (jobs : List (Job A)) (pre : List (Letter B)) (p : Pick B) (ps : List (Pick B))
    (shape : flatten ⟨pre,p::ps⟩=jobs.map (job f)) :
    ∃ (L : List (Letter A)) (q : Pick A) (qs : List (Pick A)),
      flatten ⟨L,q::qs⟩=jobs ∧ pre=L.map (letter f) ∧ p=pick f q ∧ ps=qs.map (pick f) := by
  have eq := congrArg parse shape
  rw [parse_flatten,parse_map] at eq
  have recover := flatten_parse jobs
  cases cut : parse jobs with
  | mk L qs =>
    rw [cut] at eq recover
    cases qs with
    | nil => simp [map] at eq
    | cons q qs =>
      change Runs.mk pre (p::ps)=Runs.mk (L.map (letter f)) (pick f q :: qs.map (pick f)) at eq
      obtain ⟨e₁,e₂⟩ := Runs.mk.inj eq
      obtain ⟨e₂,e₃⟩ := List.cons.inj e₂
      exact ⟨L,q,qs,recover,e₁,e₂,e₃⟩

theorem jobs_map {d : Nat} (f : A→B) (cf : Fin d→A) (sg : Fin d→Bool) (J : Finset (Fin d)) :
    WellNestedWordProblem.Exchange.CornerNode.jobs (fun j => f (cf j)) sg J=(WellNestedWordProblem.Exchange.CornerNode.jobs cf sg J).map (job f) := by
  simp [WellNestedWordProblem.Exchange.CornerNode.jobs,List.map_map,Function.comp_def,job]

#print axioms descends
end WellNestedWordProblem.Exchange.RunsMap
