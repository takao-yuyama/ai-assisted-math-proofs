import WNFactorizationPartition

/-! Simon's bounded-height factorization theorem for a word in a finite
monoid. The quantitative bound here is deliberately nonoptimal. The
construction uses the ranks of principal left ideals. On an equal-rank
run each interior cut is coloured by the prefix and the next block. -/
namespace WellNestedWordProblem.Factorization
variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M]

private theorem Run.map {P Q : ℕ→ℕ→Prop} {l r} (d : ℕ→ℕ) (step : ∀ i j, P i j → Q (d i) (d j))
    (run : Run P l r) : Run Q (d l) (d r) := by
  induction run with
  | edge p => exact .edge (step _ _ p)
  | append _ _ h₁ h₂ => exact .append h₁ h₂

omit [Fintype M] [DecidableEq M] in
private theorem reindex {A : ℕ→ℕ→Prop} {V : ℕ→ℕ→M} (d : ℕ→ℕ) (base h l r : ℕ)
    (tree : Fits (fun i j => Fits A V base (d i) (d j)) (fun i j => V (d i) (d j)) h l r) :
    Fits A V (base+h) (d l) (d r) := by
  induction h generalizing l r with
  | zero => exact tree
  | succ h ih =>
    rcases tree with old | ⟨k,le,ri⟩ | ⟨e,ee,run⟩
    · exact Or.inl (ih _ _ old)
    · exact Or.inr (Or.inl ⟨d k,ih _ _ le,ih _ _ ri⟩)
    · exact Or.inr (Or.inr ⟨e,ee,run.map d (fun i j h => ⟨ih i j h.1,h.2⟩)⟩)

private theorem collect {A : ℕ→ℕ→Prop} {V : ℕ→ℕ→M} (path : IntervalProduct V)
    {t h l r : ℕ} (lt : l<r) (total : rank (V l r)=t)
    (d : Division (fun i j => rank (V i j)=t ∧ Fits A V h i j) l r) :
    Fits A V (h+3*Fintype.card (M×M)) l r := by
  classical
  let U (i j : ℕ) := V (d.pos i) (d.pos j)
  let col (i : ℕ) : M×M := (U 0 i,U i (i+1))
  have valid (i j k : ℕ) (ij : i ≤ j) (jk : j ≤ k) (kn : k ≤ d.count) :
      U i j*U j k=U i k := path.mul _ _ _ (d.mono ij (jk.trans kn)) (d.mono jk kn)
  have same (i : ℕ) (hi : i<d.count) : rank (col i).2 ≤ rank ((col i).1*(col i).2) := by
    change rank (U i (i+1)) ≤ rank (U 0 i*U i (i+1))
    rw [valid 0 i (i+1) (Nat.zero_le _) (Nat.le_succ _) hi]
    calc
      _ = t := (d.block i hi).1
      _ = rank (U 0 d.count) := by simpa [U,d.first,d.last] using total.symm
      _ ≤ rank (U 0 (i+1)) := by
        rw [←valid 0 (i+1) d.count (Nat.zero_le _) hi le_rfl]; exact rank_left _ _
  have level (c : M×M) : ∃ e : M, e*e=e ∧ ∀ i j : ℕ, 0 < i → j<d.count → i<j → col i=c → col j=c → U i j=e := by
    by_cases witness : ∃ i j : ℕ, 0 < i ∧ j<d.count ∧ i<j ∧ col i=c ∧ col j=c
    · obtain ⟨a,b,_,bn,ab,ha,hb⟩ := witness
      obtain ⟨e,test⟩ := segment_idempotent c.1 c.2 (ha ▸ same a (by omega))
      have fixed (i j : ℕ) (jn : j<d.count) (ij : i<j) (ci : col i=c) (cj : col j=c) :
          U i j=e ∧ U i j*U i j=U i j := by
        apply test
        · refine ⟨U (i+1) j,?_⟩
          rw [←ci]; exact (valid i (i+1) j (by omega) (by omega) jn.le).symm
        · have pi : U 0 i=c.1 := congrArg Prod.fst ci
          have pj : U 0 j=c.1 := congrArg Prod.fst cj
          exact (congrArg (fun z => z*U i j) pi.symm).trans ((valid 0 i j (Nat.zero_le _) ij.le jn.le).trans pj)
      obtain ⟨be,idem⟩ := fixed a b bn ab ha hb
      exact ⟨e,be ▸ idem,fun i j _ jn ij ci cj => (fixed i j jn ij ci cj).1⟩
    · exact ⟨1,one_mul _,fun i j ip jn ij ci cj => (witness ⟨i,j,ip,jn,ij,ci,cj⟩).elim⟩
  let atom (i j : ℕ) := Fits A V h (d.pos i) (d.pos j)
  have positive : 0<d.count := by
    by_contra! z; have p := d.last; rw [show d.count=0 by omega,d.first] at p; omega
  have tree := of_palette atom U col 0 Finset.univ 0 d.count (fun i _ hi => (d.block i hi).2)
    (fun c _ => level c) 0 d.count le_rfl le_rfl positive (by simp)
  simpa [d.first,d.last] using reindex d.pos h _ 0 d.count tree

def height (M : Type) [Fintype M] := (Fintype.card M+1)*(2+3*Fintype.card (M×M))

theorem interval_forest {V : ℕ→ℕ→M} (path : IntervalProduct V) (l r : ℕ) (lt : l<r) :
    Fits (fun i j => j=i+1) V (height M) l r := by
  let A (i j : ℕ) := j=i+1
  let B := 2+3*Fintype.card (M×M)
  have inductionRank (n i j : ℕ) (ij : i<j) (deficit : Fintype.card M - rank (V i j)=n) :
      Fits A V ((n+1)*B) i j := by
    induction n using Nat.strong_induction_on generalizing i j with
    | h n ih =>
      let t := rank (V i j)
      have higher (a b : ℕ) (ab : a<b) (increase : t < rank (V a b)) : Fits A V (n*B) a b := by
        have cap := rank_le_card (V a b)
        have less : Fintype.card M-rank (V a b)<n := by dsimp [t] at increase; omega
        exact Fits.raise (Nat.mul_le_mul_right B less) (ih _ less a b ab rfl)
      obtain ⟨d⟩ := partition path (n*B) t (A:=A) (fun _ => rfl) higher i j ij rfl
      have tree := collect path ij rfl d
      have eq : n*B + 2 + 3*Fintype.card (M×M)=(n+1)*B := by dsimp [B]; ring
      rwa [eq] at tree
  exact Fits.raise (Nat.mul_le_mul_right B (Nat.succ_le_succ (Nat.sub_le _ _))) (inductionRank _ l r lt rfl)

def letters (f : ℕ→M) (i : ℕ) : ℕ→M
  | 0 => 1
  | n+1 => letters f i n*f (i+n)

omit [Fintype M] [DecidableEq M] in
theorem letters_add (f : ℕ→M) (i n k : ℕ) :
    letters f i (n+k)=letters f i n*letters f (i+n) k := by
  induction k with
  | zero => simp [letters]
  | succ k ih => simp [letters,ih,mul_assoc,Nat.add_assoc]

def wordValue (f : ℕ→M) (i j : ℕ) := letters f i (j-i)

theorem factorization_forest (f : ℕ→M) (l r : ℕ) (nonempty : l<r) :
    Fits (fun i j => j=i+1) (wordValue f) (height M) l r := by
  apply interval_forest _ l r nonempty
  constructor
  · intro i; simp [wordValue,letters]
  · intro i j k ij jk
    unfold wordValue
    rw [show k-i=(j-i)+(k-j) by omega,letters_add,show i+(j-i)=j by omega]

#print axioms factorization_forest
end WellNestedWordProblem.Factorization
