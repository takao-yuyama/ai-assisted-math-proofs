import WNPathTypes

/-! Recover the ordered list of nonempty child intervals of an idempotent
forest node, together with their monoid product and their actual bounds. -/
namespace WellNestedWordProblem.Factorization
variable {M N : Type} [Monoid M] [Monoid N]

theorem word_interval (f : ℕ→M) : IntervalProduct (wordValue f) := by
  constructor
  · intro i; simp [wordValue,letters]
  · intro i j k ij jk
    unfold wordValue
    rw [show k-i=(j-i)+(k-j) by omega,letters_add,show i+(j-i)=j by omega]

theorem map_letters (φ : M→*N) (f : ℕ→M) (i n : ℕ) :
    φ (letters f i n)=letters (fun j => φ (f j)) i n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih => simp only [letters,map_mul,ih]

theorem Run.ordered {P : ℕ→ℕ→Prop} {l r} (h : Run P l r) (pos : ∀i j,P i j→i<j) : l<r := by
  induction h with
  | edge p => exact pos _ _ p
  | append _ _ h₁ h₂ => exact h₁.trans h₂

theorem Fits.ordered (v : ℕ→ℕ→M) {h l r : ℕ} (f : Fits (fun i j => j=i+1) v h l r) : l<r := by
  induction h generalizing l r with
  | zero => change r=l+1 at f; omega
  | succ n ih =>
    rcases f with old|⟨k,a,b⟩|⟨e,_,run⟩
    · exact ih old
    · exact (ih a).trans (ih b)
    · exact run.ordered (fun _ _ p => ih p.1)

theorem Run.pieces {P : ℕ→ℕ→Prop} {l r} (h : Run P l r) (pos : ∀i j,P i j→i<j)
    {v : ℕ→ℕ→M} (m : IntervalProduct v) :
    ∃ p : List (ℕ×ℕ),p≠[] ∧ (∀z∈p,l≤z.1 ∧ z.2≤r ∧ P z.1 z.2) ∧
      (p.map (fun z => v z.1 z.2)).prod=v l r := by
  induction h with
  | @edge i j a =>
    exact ⟨[(i,j)],by simp,by simpa using a,by simp⟩
  | @append i k j a b ih jh =>
    obtain ⟨p,pne,hp,prodP⟩ := ih
    obtain ⟨q,qne,hq,prodQ⟩ := jh
    have ik := (a.ordered pos).le
    have kj := (b.ordered pos).le
    refine ⟨p++q,by simp [pne],?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with left|right
      · obtain ⟨lo,hi,ok⟩ := hp z left; exact ⟨lo,hi.trans kj,ok⟩
      · obtain ⟨lo,hi,ok⟩ := hq z right; exact ⟨ik.trans lo,hi,ok⟩
    · simpa only [List.map_append,List.prod_append,prodP,prodQ] using m.mul i k j ik kj

theorem Run.constant {P : ℕ→ℕ→Prop} {l r} (h : Run P l r) (pos : ∀i j,P i j→i<j)
    {v : ℕ→ℕ→M} (m : IntervalProduct v) {e : M} (idem : e*e=e)
    (same : ∀i j,P i j→v i j=e) : v l r=e := by
  induction h with
  | edge a => exact same _ _ a
  | @append i k j a b ih jh => rw [←m.mul i k j (a.ordered pos).le (b.ordered pos).le,ih,jh,idem]

end WellNestedWordProblem.Factorization

namespace WellNestedWordProblem.PathShape.Arrow
variable {V M : Type} [DecidableEq V] [Monoid M]

theorem idempotent_edge {a b : V} {s : M} (h : edge a b s*edge a b s=edge a b s) :
    b=a ∧ s*s=s := by
  change (if b=a then edge a b (s*s) else zero)=edge a b s at h
  split at h
  next eq => exact ⟨eq,(edge.inj h).2.2⟩
  next => cases h

end WellNestedWordProblem.PathShape.Arrow
