import WNQuotientRegionPartition

/-! On a successful derivation the number of holes, the count of good
regions and the weight of any separately colored separator can be compared
on the same concrete tree of grammatical fragments. -/
namespace WellNestedWordProblem.Quotient.ManyRegions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionWeights WellNestedWordProblem.Quotient.RegionTree
  WellNestedWordProblem.Quotient.RegionPartition
variable {N T : Type} {G : Grammar T N}

def holes (p : Piece G) := p.ports.length
def good (r : List (Piece G)) := r.filter (fun p => decide (holes p≤2))

private theorem edge_forest (cs : List (Tree G))
    (local_ : ∀t∈cs,MCFG.value holes (pieces t)+1=(pieces t).length) :
    MCFG.value holes (forest cs)+cs.length=(forest cs).length := by
  induction cs with
  | nil => simp [forest]
  | cons t ts ih =>
    have a := local_ t (by simp)
    have b := ih (fun u mem => local_ u (by simp [mem]))
    simp only [forest,MCFG.value_append,List.length_append,List.length_cons]
    omega

theorem edges {t : Tree G} (v : Valid t) : MCFG.value holes (pieces t)+1=(pieces t).length := by
  induction v with
  | node p cs groups _ _ ih =>
    have tot := edge_forest cs ih
    have eq : cs.length=holes p := by simpa [holes] using congrArg List.length groups
    simp only [pieces,MCFG.value_cons,List.length_cons]
    omega

private theorem few_bad (r : List (Piece G)) : 3*(r.length-(good r).length)≤MCFG.value holes r ∧ (good r).length≤r.length := by
  induction r with
  | nil => simp [good]
  | cons a as ih =>
    by_cases h : holes a≤2
    · simp only [good,List.filter_cons,decide_eq_true_eq,h,ite_true,List.length_cons,MCFG.value_cons] at ih ⊢; omega
    · have large : 3≤holes a := by omega
      simp only [good,List.filter_cons,decide_eq_true_eq,h,ite_false,List.length_cons,MCFG.value_cons] at ih ⊢; omega

private theorem bounded {X : Type} (f : X→Nat) (xs : List X) (U : Nat) (all : ∀x∈xs,f x≤U) :
    MCFG.value f xs≤U*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := all a (by simp)
    have t := ih (fun x hx => all x (by simp [hx]))
    simp only [MCFG.value_cons,List.length_cons,Nat.mul_succ]; omega

theorem supply {f : T→Nat} {M U : Nat} {c : Cut G} (s : State f M U c) :
    let rs := forest c.children
    2*rs.length≤3*(good rs).length ∧ MCFG.value f (output c.top).flatten≤(M-1)+U*rs.length := by
  let rs := forest c.children
  have eq := edge_forest c.children (fun t h => edges (c.typed t h))
  have bad := few_bad rs
  have much := bounded (weight f) rs U (fun r h => (s.below r h).2)
  have count := s.conservation f
  change _+MCFG.value (weight f) rs=_ at count
  change MCFG.value holes rs+_=rs.length at eq
  have := s.small
  change 2*rs.length≤3*(good rs).length ∧ _≤(M-1)+U*rs.length
  constructor <;> omega

private theorem blocked {X : Type} (s : List X) (b : X→Bool) (w : X→Nat)
    (pos : ∀x∈s,b x=true → 0<w x) : (s.filter b).length≤MCFG.value w s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have end_ := ih (fun x hx => pos x (by simp [hx]))
    by_cases ha : b a=true
    · have head := pos a (by simp) ha
      simp [ha,MCFG.value_cons]; omega
    · simp [ha,MCFG.value_cons]; omega

/-- A common tree and a second independently chosen terminal weight
select a good region which owns no letters of the separator. -/
theorem avoids {f : T→Nat} {M U : Nat} {c : Cut G} (s : State f M U c) (charge : T→Nat)
    (plenty : MCFG.value charge (output c.top).flatten<(good (forest c.children)).length) :
    ∃r∈forest c.children,holes r≤2 ∧ M≤weight f r ∧ weight f r≤U ∧ weight charge r=0 := by
  classical
  let rs := forest c.children
  by_contra! none
  have positive : ∀r∈rs,decide (holes r≤2)=true → 0<weight charge r := by
    intro r hr h
    have b := s.below r hr
    exact Nat.pos_of_ne_zero (none r hr (of_decide_eq_true h) b.1 b.2)
  have bound := blocked rs (fun p => decide (holes p≤2)) (weight charge) positive
  have conserve := s.conservation charge
  change _+MCFG.value (weight charge) rs=_ at conserve
  change _<(rs.filter (fun p => decide (holes p≤2))).length at plenty
  omega

#print axioms supply
#print axioms avoids
end WellNestedWordProblem.Quotient.ManyRegions
