import WNExchangeChain
import WNExchangeSwitches

/-! The complete decomposition of the original child list at precisely the
chosen children. Every internal sign change of a branch has exactly the gap
coefficient constructed by the lower-degree induction. -/
namespace WellNestedWordProblem.Exchange.Runs
open WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Switches
variable {G : Type} [Group G]

abbrev Letter (G : Type) := G × Bool
abbrev Job (G : Type) := G × Bool × Bool
abbrev Pick (G : Type) := Letter G × List (Letter G)

structure Runs (G : Type) where
  pre : List (Letter G)
  picks : List (Pick G)

def miss (z : Letter G) : Job G := (z.1,z.2,false)
def hit (z : Letter G) : Job G := (z.1,z.2,true)

def flatten (s : Runs G) := s.pre.map miss ++ s.picks.flatMap (fun p => hit p.1 :: p.2.map miss)

def parse : List (Job G) → Runs G
  | [] => ⟨[],[]⟩
  | (c,b,j)::ys => let s := parse ys
                    if j then ⟨[],((c,b),s.pre)::s.picks⟩ else ⟨(c,b)::s.pre,s.picks⟩

omit [Group G] in
theorem flatten_parse (ys : List (Job G)) : flatten (parse ys) = ys := by
  induction ys with
  | nil => rfl
  | cons q ys ih => obtain ⟨c,b,j⟩ := q; cases j <;> simpa [parse,flatten,miss,hit] using ih

omit [Group G] in
theorem size (ys : List (Job G)) : (parse ys).picks.length=ys.countP (fun j => j.2.2) := by
  induction ys with
  | nil => rfl
  | cons q ys ih => obtain ⟨c,b,j⟩ := q; cases j <;> simp [parse,ih]

def start (u v : G) (a : Pick G) := a.1.1 * leftPart a.1.2 u v
def stop (u h v : G) (a : Pick G) := rightPart a.1.2 u v * a.1.1⁻¹ * constants u h v a.2

def body (u h v : G) (p : Pick G) : List (Pick G) → Chain G
  | [] => .end_ p.1.2
  | t::ts => .step p.1.2 (connector u h v p.1.1 t.1.1 p.1.2 t.1.2 p.2) (body u h v t ts)

def finalPart (u h v : G) (p : Pick G) : List (Pick G) → G
  | [] => stop u h v p
  | t::ts => finalPart u h v t ts

def branch (h u v : G) (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) : Branch G where
  left := central h u v p.1.1 p.1.2 pre
  body := body u h v p ps
  right := finalPart u h v p ps * u

@[simp] theorem first_body (u h v : G) (p : Pick G) (ps : List (Pick G)) : first (body u h v p ps)=p.1.2 := by
  cases ps <;> rfl
@[simp] theorem arity_body (u h v : G) (p : Pick G) (ps : List (Pick G)) : arity (body u h v p ps)=ps.length+1 := by
  induction ps generalizing p with
  | nil => rfl
  | cons j js ih => simp [body,arity,ih]

def edges (u h v : G) (p : Pick G) : List (Pick G) → List G
  | [] => []
  | t::ts => junction p.1.2 t.1.2 (connector u h v p.1.1 t.1.1 p.1.2 t.1.2 p.2) ++ edges u h v t ts

theorem switches_body (u h v : G) (p : Pick G) (ps : List (Pick G)) : switches (body u h v p ps)=edges u h v p ps := by
  induction ps generalizing p with
  | nil => rfl
  | cons j js ih => simp [body,switches,edges,ih]

theorem branch_eval (h u v x : G) (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) :
    (branch h u v pre p ps).run x = F h u v x (flatten ⟨pre,p::ps⟩) := by
  let val (q : Job G) := conjugate q.1 (signed q.2.1 (u * (if q.2.2 then x else h) * v))
  have misses (ls : List (Letter G)) : ((ls.map miss).map val).prod=constants u h v ls := by simp [val,constants,miss,Function.comp_def]
  let selected (j : Pick G) := hit j.1 :: j.2.map miss
  have bound (j : Pick G) : ((selected j).map val).prod = start u v j * signed j.1.2 x * stop u h v j := by
    simp only [selected,List.map_cons,List.prod_cons,misses]
    change conjugate j.1.1 (signed j.1.2 (u*x*v)) * constants u h v j.2 = _
    rw [sandwich j.1.2 x u v]
    simp [start,stop,conjugate,mul_assoc]
  have joinEval (q : Pick G) (qs : List (Pick G)) : start u v q * run x (body u h v q qs)*finalPart u h v q qs =
      (((q::qs).flatMap selected).map val).prod := by
    induction qs generalizing q with
    | nil => simpa [body,run,finalPart] using (bound q).symm
    | cons t ts ih =>
      change _ = (((selected q ++ (t::ts).flatMap selected).map val)).prod
      rw [List.map_append,List.prod_append,bound,←ih t]
      simp [body,run,finalPart,connector,start,stop,mul_assoc]
  change _=v*((flatten ⟨pre,p::ps⟩).map val).prod*u
  rw [flatten,List.map_append,List.prod_append,misses,←joinEval p ps]
  simp [Branch.run,branch,central,start,mul_assoc]

theorem all_switches (h u v u' v' : G) (pre : List (Letter G)) (p : Pick G) (ps : List (Pick G)) :
    switches (WellNestedWordProblem.Exchange.Chain.compare (branch h u v pre p ps) (branch h u' v' pre p ps)) =
      (edges u' h v' p ps).reverse.map (·⁻¹) ++
      [(central h u' v' p.1.1 p.1.2 pre)⁻¹*central h u v p.1.1 p.1.2 pre] ++ edges u h v p ps := by
  rw [comparison_switches _ _ (by simp [branch])]
  simp [branch,switches_body]

#print axioms all_switches
#print axioms branch_eval
end WellNestedWordProblem.Exchange.Runs
