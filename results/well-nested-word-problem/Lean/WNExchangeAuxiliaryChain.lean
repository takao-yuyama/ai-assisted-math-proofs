import WNExchangeRuns

/-! In each auxiliary gap word, the switches are exactly the conjugated
consecutive normalized differences. Appending one positive letter also gives
the central positive case, including an empty intermediate run. -/
namespace WellNestedWordProblem.Exchange.AuxiliaryChain
open WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Switches
variable {G : Type} [Group G]

def plain (a : Letter G) : Pick G := (a,[])

def differences (a : Letter G) : List (Letter G) → List (Bool×G)
  | [] => []
  | b::bs => (if a.2=b.2 then [] else [(a.2,a.1⁻¹*b.1)]) ++ differences b bs

def bare (l r : G) (a : Letter G) (as : List (Letter G)) : Branch G :=
  ⟨start l r (plain a),body l 1 r (plain a) (as.map plain),finalPart l 1 r (plain a) (as.map plain)⟩

theorem bare_value (l r x : G) (a : Letter G) (as : List (Letter G)) :
    (bare l r a as).run x = constants l x r (a::as) := by
  have digits (ys : List (Letter G)) : (ys.map plain).flatMap (fun p => hit p.1 :: p.2.map miss) = ys.map hit := by
    induction ys with
    | nil => rfl
    | cons b bs ih => simp [plain,ih]
  have br := branch_eval 1 l r x [] (plain a) (as.map plain)
  have flat : flatten ⟨[],plain a::as.map plain⟩ = (a::as).map hit := by simpa [flatten,plain] using congrArg (hit a :: ·) (digits as)
  rw [flat] at br
  have readHit (zs : List (Letter G)) : F 1 l r x (zs.map hit) = r*constants l x r zs*l := by simp [F,hit,constants,Function.comp_def]
  rw [readHit] at br
  have stripped := congrArg (fun z : G => r⁻¹*z*l⁻¹) br
  simpa [WellNestedWordProblem.Exchange.Runs.branch,Branch.run,bare,start,central,plain,constants,mul_assoc] using stripped

theorem bare_switches (l r : G) (a : Letter G) (as : List (Letter G)) :
    switches (bare l r a as).body = (differences a as).map (fun z => conjugate (rightPart z.1 l r) z.2) := by
  change switches (body l 1 r (plain a) (as.map plain)) = _
  rw [switches_body]
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,edges,differences,List.map_append,ih]
    cases fa : a.2 <;> cases fb : b.2 <;> simp [junction,plain,fa,fb,connector,conjugate,rightPart,leftPart,constants,mul_assoc]

theorem unroll_gap (s : Bool) (fixed h x c c' : G) (mid : List (Letter G)) :
    connector (if s then x else fixed) h (if s then fixed else x) c c' s (!s) mid =
      (if s then fixed*c⁻¹ else fixed⁻¹*c⁻¹) *
      constants (if s then 1 else fixed*h) x (if s then h*fixed else 1) mid *
      (if s then c'*fixed⁻¹ else c'*fixed) := by
  cases s <;> simp [connector,rightPart,leftPart,constants,mul_assoc]

theorem unroll_central (s : Bool) (h u v c : G) (mid : List (Letter G)) :
    central h u v c s mid = v * constants 1 u (h*v) (mid ++ if s then [(c,true)] else []) *
      (if s then c*(h*v)⁻¹ else c*v⁻¹) := by
  cases s <;> simp [central,constants,conjugate,signed,leftPart,mul_assoc]

#print axioms bare_switches
#print axioms unroll_central
end WellNestedWordProblem.Exchange.AuxiliaryChain
