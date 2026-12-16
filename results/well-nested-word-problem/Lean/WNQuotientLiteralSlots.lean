import WNQuotientManyRegions

/-! Each component is split at its surviving variables, including empty
terminal runs. This is the actual material that moves when the fragment
is replaced while the hole subtrees are kept. -/
namespace WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionWeights WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree
  WellNestedWordProblem.Quotient.RegionPartition WellNestedWordProblem.Quotient.ManyRegions WellNestedWordProblem.Quotient.VariableBudget
variable {T N : Type} {G : Grammar T N}

structure Component (T : Type) where
  front : List T
  after : List (Variable × List T)

def split : Term T→Component T
  | [] => ⟨[],[]⟩
  | .inl a::ts => let r := split ts; ⟨a::r.front,r.after⟩
  | .inr v::ts => let r := split ts; ⟨[],(v,r.front)::r.after⟩

def runs (c : Component T) := c.front::c.after.map Prod.snd

def render (args : List (Tuple T)) (c : Component T) :=
  c.front++c.after.flatMap (fun (v,w) => evalSymbol args (.inr v)++w)

theorem assemble_component (args : List (Tuple T)) (ts : Term T) :
    render args (split ts)=ts.flatMap (evalSymbol args) := by
  induction ts with
  | nil => rfl
  | cons s ss ih => cases s with
    | inl a => simpa [split,render,evalSymbol] using congrArg (List.cons a) ih
    | inr v =>
      simpa [split,render,List.append_assoc] using congrArg (List.append (evalSymbol args (.inr v))) ih

theorem literals_component (ts : Term T) : (runs (split ts)).flatten=terminals [ts] := by
  induction ts with
  | nil => rfl
  | cons s ss ih => cases s with
    | inl a => simpa [split,runs,terminals] using congrArg (List.cons a) ih
    | inr v => simpa [split,runs,terminals] using ih

theorem run_count (ts : Term T) : (runs (split ts)).length=(vars [ts]).length+1 := by
  induction ts with
  | nil => rfl
  | cons s ss ih => cases s with
    | inl a => simpa [split,runs,vars] using ih
    | inr v => simp [split,runs,vars] at ih ⊢; omega

def slots (p : Piece G) := p.terms.flatMap (fun t => runs (split t))

theorem literals (ts : List (Term T)) :
    (ts.flatMap (fun t => runs (split t))).flatten=terminals ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,List.flatten_append,literals_component,ih]; simp [terminals]

theorem slots_length (p : Piece G) : (slots p).length=p.terms.length+(vars p.terms).length := by
  unfold slots
  induction p.terms with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append,run_count,ih]
    simp [vars]; omega

theorem slots_weight (f : T→Nat) (p : Piece G) : MCFG.value f (slots p).flatten=weight f p := by
  rw [slots,literals]; rfl

theorem width {k : Nat} (rank : ∀A,G.arity A≤k) {p : Piece G} (budget : Budget p) (two : holes p≤2) :
    (slots p).length≤3*k := by
  have arity := p.sound.1.trans_le (rank p.root)
  have local_ (xs : List N) : MCFG.value G.arity xs≤xs.length*k := by
    induction xs with
    | nil => simp
    | cons a as ih => simp only [MCFG.value_cons,List.length_cons,Nat.succ_mul]; have := rank a; omega
  have cap := (local_ p.ports).trans (Nat.mul_le_mul_right k two)
  change (vars p.terms).length≤_ at budget
  rw [slots_length]; omega

theorem separated_slots {f : T→Nat} {k M U : Nat} (rank : ∀A,G.arity A≤k) {c : Cut G}
    (s : State f M U c) (charge : T→Nat)
    (enough : MCFG.value charge (output c.top).flatten<(good (forest c.children)).length) :
    ∃p∈forest c.children,(slots p).length≤3*k ∧ M≤MCFG.value f (slots p).flatten ∧
      MCFG.value f (slots p).flatten≤U ∧ MCFG.value charge (slots p).flatten=0 := by
  obtain ⟨p,member,two,lo,hi,none⟩ := avoids s charge enough
  exact ⟨p,member,width rank (WellNestedWordProblem.Quotient.LinearPorts.budget_of_linear (s.portLinearity p (by simp [member]))) two,by simpa only [slots_weight] using lo,
    by simpa only [slots_weight] using hi,by simpa only [slots_weight] using none⟩

#print axioms separated_slots
end WellNestedWordProblem.Quotient.LiteralSlots
