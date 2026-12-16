import WNGraphPairRank
import Mathlib.Data.Fintype.BigOperators
namespace WellNestedWordProblem.GraphPair
open scoped BigOperators
variable {S I T:Type} [Fintype S]

/-- Each crossover label represents an oriented target edge and the two
compatible pieces on either side. Turn coordinates record the
preimages of individual target Whitehead edges at a star. -/
structure Stars (S I T:Type) where
  outgoing : S→I→ℕ
  incoming : S→I→ℕ
  turns : S→T→ℕ

def total (v:S→ℕ) (x:S→ℕ) := ∑s,x s*v s

theorem total_add (v x y:S→ℕ) : total v (x+y)=total v x+total v y := by
  simp [total,add_mul,Finset.sum_add_distrib]

def starRows (P:Stars S I T) (base:T) (j:I⊕T) : (S→ℕ)×(S→ℕ) :=
  match j with
  | .inl i => (fun s=>P.outgoing s i,fun s=>P.incoming s i)
  | .inr t => (fun s=>P.turns s t,fun s=>P.turns s base)

def defect (P:Stars S I T) (base:T) : (S→ℕ)→+(I⊕T→ℤ) where
  toFun x j := (total (starRows P base j).1 x:Int)-total (starRows P base j).2 x
  map_zero' := by ext j; simp [total]
  map_add' x y := by ext j; simp [total_add]; abel

theorem equations (P:Stars S I T) (base:T) (x:S→ℕ) : x∈solutions (defect P base) ↔
    (∀i,total (fun s=>P.outgoing s i) x=total (fun s=>P.incoming s i) x) ∧
    (∀t,total (fun s=>P.turns s t) x=total (fun s=>P.turns s base) x) := by
  change defect P base x=0 ↔ _
  constructor
  · intro h
    constructor
    · intro i; have e := congrFun h (.inl i)
      change (↑(total (fun s=>P.outgoing s i) x):Int)-total (fun s=>P.incoming s i) x=0 at e; omega
    · intro t; have e := congrFun h (.inr t)
      change (↑(total (fun s=>P.turns s t) x):Int)-total (fun s=>P.turns s base) x=0 at e; omega
  · rintro ⟨glue,adm⟩; ext j; cases j with
    | inl i => simp [defect,starRows,glue]
    | inr t => change (↑(total (fun s=>P.turns s t) x):Int)-total (fun s=>P.turns s base) x=0; rw [adm t,sub_self]

def rationalTotal (v:S→ℚ) : (S→ℕ)→+ℚ where
  toFun x := ∑s,(x s:ℚ)*v s
  map_zero' := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]

theorem rational_count (v x:S→ℕ) : rationalTotal (fun s=>(v s:ℚ)) x=(total v x:ℚ) := by
  simp [rationalTotal,total,Nat.cast_sum,Nat.cast_mul]

theorem degree_pos (P:Stars S I T) (base:T) (covers:∀s: S,∃t,0<P.turns s t)
    {x:S→ℕ} (feas:x∈solutions (defect P base)) (nz:x≠0) : 0<total (fun s=>P.turns s base) x := by
  classical
  obtain ⟨s,nonzero⟩ := Function.ne_iff.mp nz
  obtain ⟨t,hit⟩ := covers s
  have eq := ((equations P base x).mp feas).2 t
  rw [←eq]
  change 0<∑j,x j*P.turns j t
  exact (Nat.mul_pos (Nat.pos_of_ne_zero nonzero) hit).trans_le
    (Finset.single_le_sum (fun j _=>Nat.zero_le (x j*P.turns j t)) (Finset.mem_univ s))

theorem maximal_star_counts (P:Stars S I T) (base:T) (chi:S→ℚ) (covers:∀s:S,∃t,0<P.turns s t)
    (live:∃x∈solutions (defect P base),x≠0) :
    ∃w∈solutions (defect P base),w≠0 ∧ ∀x∈solutions (defect P base),x≠0 →
      rationalTotal chi x/(total (fun s=>P.turns s base) x:ℚ)≤
        rationalTotal chi w/(total (fun s=>P.turns s base) w:ℚ) := by
  let d := rationalTotal (fun s=>(P.turns s base:ℚ))
  have positive : ∀x∈solutions (defect P base),x≠0→0<d x := by
    intro x hx nz; rw [show d x=(total (fun s=>P.turns s base) x:ℚ) from rational_count _ _]
    exact_mod_cast degree_pos P base covers hx nz
  simpa only [d,rational_count] using maximal_rank (defect P base) (rationalTotal chi) d positive live

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.maximal_star_counts
