import KanazawaSalvati.FiniteRank.RationalSyntax
import KanazawaSalvati.FiniteRank.FourierMotzkin

/-! A finite branch compiler for rational expressions. Affine operations preserve
a branch; a minimum or maximum adds one comparison and allows either choice at
equality. A branch and its source formula are checked at the same assignment. -/

namespace WellNestedWordProblem.MCFG.FiniteRank.RationalExpr
open WellNestedWordProblem.MCFG.FiniteRank.FourierMotzkin

private structure Aff (n : ℕ) where
  coeff : Fin n → ℚ
  offset : ℚ

variable {K : Type*} [Field K]

private def readAff (x : Fin n → K) (a : Aff n) := (∑ i, a.coeff i*x i) + a.offset
private def avar (i : Fin n) : Aff n := ⟨fun j => if i=j then 1 else 0,0⟩
private def aconst (q : ℚ) : Aff n := ⟨fun _ => 0,q⟩
private def aadd (a b : Aff n) : Aff n := ⟨fun i => a.coeff i+b.coeff i,a.offset+b.offset⟩
private def ascale (q : ℚ) (a : Aff n) : Aff n := ⟨fun i => q*a.coeff i,q*a.offset⟩
private def compareAff (a b : Aff n) : Row n := ⟨fun i => a.coeff i-b.coeff i,b.offset-a.offset⟩

private theorem read_var (x : Fin n → K) (i : Fin n) : readAff x (avar i) = x i := by
  simp [readAff,avar,apply_ite Rat.cast,ite_mul]
private theorem read_const (x : Fin n → K) (q : ℚ) : readAff x (aconst q) = (q:K) := by
  simp [readAff,aconst]

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem read_add (x : Fin n → K) (a b : Aff n) :
    readAff x (aadd a b) = readAff x a + readAff x b := by
  simp [readAff,aadd,add_mul,Finset.sum_add_distrib]; ac_rfl
private theorem read_scale (x : Fin n → K) (q : ℚ) (a : Aff n) :
    readAff x (ascale q a) = q*readAff x a := by
  simp [readAff,ascale,mul_assoc,← Finset.mul_sum,mul_add]
private theorem compare_iff (x : Fin n → K) (a b : Aff n) :
    (compareAff a b).HoldsIn x ↔ readAff x a ≤ readAff x b := by
  simp only [compareAff,Row.HoldsIn,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,readAff]
  constructor <;> intro h <;> linarith

private abbrev Branches (n : ℕ) := List (List (Row n))
private def Sat (x : Fin n → K) (bs : Branches n) : Prop := ∃ rs ∈ bs, ∀ r ∈ rs, r.HoldsIn x
private def require (r : Row n) (bs : Branches n) := bs.map (r :: ·)
private def splitAt (a b : Aff n) (lo hi : Branches n) :=
  require (compareAff a b) lo ++ require (compareAff b a) hi

omit [IsStrictOrderedRing K] in
private theorem sat_require (x : Fin n → K) (r : Row n) (bs : Branches n) :
    Sat x (require r bs) ↔ r.HoldsIn x ∧ Sat x bs := by
  constructor
  · rintro ⟨s,hs,ok⟩
    obtain ⟨s,hrs,rfl⟩ := List.mem_map.mp hs
    exact ⟨ok _ (by simp),s,hrs,fun u hu => ok u (by simp [hu])⟩
  · rintro ⟨ok,s,hs,oks⟩
    exact ⟨r::s,List.mem_map.mpr ⟨s,hs,rfl⟩,fun u hu =>
      (List.mem_cons.mp hu).elim (fun h => h ▸ ok) (oks u)⟩

private theorem sat_split (x : Fin n → K) (a b : Aff n) (lo hi : Branches n) :
    Sat x (splitAt a b lo hi) ↔
      (readAff x a ≤ readAff x b ∧ Sat x lo) ∨ (readAff x b ≤ readAff x a ∧ Sat x hi) := by
  have append (u v : Branches n) : Sat x (u++v) ↔ Sat x u ∨ Sat x v := by
    simp only [Sat,List.mem_append,or_and_right,exists_or]
  rw [splitAt,append,sat_require,sat_require,compare_iff,compare_iff]

private def compileValue (e : RationalExpr (Fin n)) (k : Aff n → Branches n) : Branches n :=
  match e with
  | .var i => k (avar i)
  | .const q => k (aconst q)
  | .scale q a => compileValue a (fun f => k (ascale q f))
  | .add a b => compileValue a (fun f => compileValue b (fun g => k (aadd f g)))
  | .min a b => compileValue a (fun f => compileValue b (fun g => splitAt f g (k f) (k g)))
  | .max a b => compileValue a (fun f => compileValue b (fun g => splitAt f g (k g) (k f)))

private def Correct (x : Fin n → K) (e : RationalExpr (Fin n)) : Prop :=
  ∀ (k : Aff n → Branches n) (P : K → Prop), (∀ f, Sat x (k f) ↔ P (readAff x f)) →
    (Sat x (compileValue e k) ↔ P (eval x e))

omit [IsStrictOrderedRing K] in
private theorem compile_two {x : Fin n → K} {a b : RationalExpr (Fin n)} (ha : Correct x a)
    (hb : Correct x b) (k : Aff n → Aff n → Branches n) (P : K → K → Prop)
    (ok : ∀ f g, Sat x (k f g) ↔ P (readAff x f) (readAff x g)) :
    Sat x (compileValue a (fun f => compileValue b (k f))) ↔ P (eval x a) (eval x b) :=
  ha _ (fun p => P p (eval x b)) (fun f => hb _ (P (readAff x f)) (ok f))

private theorem compile_correct (x : Fin n → K) (e : RationalExpr (Fin n)) : Correct x e := by
  induction e with
  | var i => intro k P ok; simpa only [compileValue,eval,read_var] using ok (avar i)
  | const q => intro k P ok; simpa [compileValue,eval,read_const] using ok (aconst q)
  | scale q a ih =>
    intro k P ok
    apply ih _ (fun p => P (q*p))
    intro f; simpa only [read_scale] using ok (ascale q f)
  | add a b ha hb =>
    intro k P ok
    apply compile_two ha hb _ (fun p q => P (p+q))
    intro f g; simpa only [read_add] using ok (aadd f g)
  | min a b ha hb =>
    intro k P ok
    apply compile_two ha hb _ (fun p q => P (Min.min p q))
    intro f g
    rw [sat_split,ok,ok]
    rw [min_def]; split_ifs <;> grind
  | max a b ha hb =>
    intro k P ok
    apply compile_two ha hb _ (fun p q => P (Max.max p q))
    intro f g
    rw [sat_split,ok,ok]
    rw [max_def]; split_ifs <;> grind

/-- Each branch is a conjunction of weak affine inequalities. -/
def linearBranches : List (RationalExpr (Fin n) × RationalExpr (Fin n)) → List (List (Row n))
  | [] => [[]]
  | (a,b)::rest => compileValue a (fun f => compileValue b (fun g =>
      require (compareAff f g) (linearBranches rest)))

/-- The branch selection preserves exactly the same assignment. -/
theorem linearBranches_iff_in (cs : List (RationalExpr (Fin n) × RationalExpr (Fin n))) (x : Fin n → K) :
    (∃ rs ∈ linearBranches cs, ∀ r ∈ rs, r.HoldsIn x) ↔ Satisfied cs x := by
  induction cs with
  | nil => simp [linearBranches,Satisfied]
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    have main := compile_two (compile_correct x a) (compile_correct x b)
      (fun f g => require (compareAff f g) (linearBranches rest))
      (fun p q => p ≤ q ∧ Satisfied rest x)
      (fun f g => (sat_require ..).trans (and_congr (compare_iff x f g) ih))
    exact main.trans (by simp [Satisfied])

/-- Rational specialization of the same-assignment theorem. -/
theorem linearBranches_iff (cs : List (RationalExpr (Fin n) × RationalExpr (Fin n))) (x : Fin n → ℚ) :
    (∃ rs ∈ linearBranches cs, ∀ r ∈ rs, r.Holds x) ↔ Satisfied cs x := by
  simpa only [Row.holdsIn_rat] using linearBranches_iff_in cs x

/-- Decide existence of an assignment satisfying all comparisons. -/
def feasible (cs : List (RationalExpr (Fin n) × RationalExpr (Fin n))) : Bool :=
  (linearBranches cs).any FourierMotzkin.feasible

/-- Both compilation steps preserve feasibility directly in the assignment field. -/
theorem feasible_iff_in (cs : List (RationalExpr (Fin n) × RationalExpr (Fin n))) :
    feasible cs = true ↔ ∃ x : Fin n → K, Satisfied cs x := by
  simp only [feasible,List.any_eq_true,FourierMotzkin.feasible_iff_in (K := K)]
  constructor
  · rintro ⟨rs,h, x,ok⟩
    exact ⟨x,(linearBranches_iff_in cs x).mp ⟨rs,h,ok⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨rs,hrs,ok⟩ := (linearBranches_iff_in cs x).mpr h
    exact ⟨rs,hrs,x,ok⟩

theorem feasible_iff (cs : List (RationalExpr (Fin n) × RationalExpr (Fin n))) :
    feasible cs = true ↔ ∃ x : Fin n → ℚ, Satisfied cs x := feasible_iff_in cs

theorem feasible_iff_real (cs : List (RationalExpr (Fin n) × RationalExpr (Fin n))) :
    feasible cs = true ↔ ∃ x : Fin n → ℝ, Satisfied cs x := feasible_iff_in cs

end WellNestedWordProblem.MCFG.FiniteRank.RationalExpr
