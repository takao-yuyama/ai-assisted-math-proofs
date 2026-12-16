import WNFactorizationCuts
import WNFactorizationRank

/-! Partition an interval of rank r into rank-r blocks of bounded height.
Each block, apart from a possible last suffix, ends at the first point
where the rank has fallen to r. -/
namespace WellNestedWordProblem.Factorization
variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M]

structure IntervalProduct (V : ℕ→ℕ→M) : Prop where
  empty (i : ℕ) : V i i = 1
  mul (i j k : ℕ) : i ≤ j → j ≤ k → V i j * V j k = V i k

structure Division (P : ℕ→ℕ→Prop) (l r : ℕ) where
  count : ℕ
  pos : ℕ→ℕ
  first : pos 0=l
  last : pos count=r
  step (k) : k<count → pos k<pos (k+1)
  block (k) : k<count → P (pos k) (pos (k+1))

def Division.one {P : ℕ→ℕ→Prop} {l r : ℕ} (lt : l<r) (ok : P l r) : Division P l r where
  count := 1
  pos k := if k=0 then l else r
  first := by simp
  last := by simp
  step k hk := by
    obtain rfl : k=0 := by omega
    simpa using lt
  block k hk := by
    obtain rfl : k=0 := by omega
    simpa using ok

def Division.cons {P : ℕ→ℕ→Prop} {l m r : ℕ} (lt : l<m) (ok : P l m) (d : Division P m r) :
    Division P l r where
  count := d.count+1
  pos := fun k => Nat.casesOn k l d.pos
  first := rfl
  last := d.last
  step k hk := by cases k with
                  | zero => simpa [d.first] using lt
                  | succ k => exact d.step k (by omega)
  block k hk := by cases k with
                   | zero => simpa [d.first] using ok
                   | succ k => exact d.block k (by omega)

theorem Division.mono {P : ℕ→ℕ→Prop} {l r : ℕ} (d : Division P l r) {i j : ℕ}
    (ij : i ≤ j) (jn : j ≤ d.count) : d.pos i ≤ d.pos j := by
  induction ij with
  | refl => exact le_rfl
  | @step j ij ih => exact (ih (by omega)).trans (d.step j (by omega)).le

theorem partition {A : ℕ→ℕ→Prop} {V : ℕ→ℕ→M} (path : IntervalProduct V) (h t : ℕ)
    (atom : ∀ i, A i (i+1))
    (higher : ∀ i j, i<j → t < rank (V i j) → Fits A V h i j)
    (l r : ℕ) (lt : l<r) (rk : rank (V l r)=t) :
    Nonempty (Division (fun i j => rank (V i j)=t ∧ Fits A V (h+2) i j) l r) := by
  classical
  have by_size (n i j : ℕ) (length : j-i=n) (ij : i<j) (value : rank (V i j)=t) :
      Nonempty (Division (fun a b => rank (V a b)=t ∧ Fits A V (h+2) a b) i j) := by
    induction n using Nat.strong_induction_on generalizing i j with
    | h n ih =>
      have witness : ∃ s : ℕ, i<s ∧ s ≤ j ∧ rank (V i s)=t := ⟨j,ij,le_rfl,value⟩
      let s := Nat.find witness
      obtain ⟨is_,sj,rs⟩ := Nat.find_spec witness
      change i<s at is_
      change s ≤ j at sj
      change rank (V i s)=t at rs
      have single (a : ℕ) : Fits A V h a (a+1) := Fits.raise (Nat.zero_le _) (atom a)
      have head : Fits A V (h+1) i s := by
        by_cases adj : s=i+1
        · rw [adj]; exact Or.inl (single i)
        · have prior : t ≤ rank (V i (s-1)) := by
            rw [←rs,←path.mul i (s-1) s (by omega) (by omega)]
            exact rank_left _ _
          have ne : rank (V i (s-1))≠t := by
            intro eq
            exact Nat.find_min witness (show s-1<s by omega) ⟨by omega,by omega,eq⟩
          have pre := higher i (s-1) (by omega) (by omega)
          have final := single (s-1)
          rw [show s-1+1=s by omega] at final
          exact Or.inr (Or.inl ⟨s-1,pre,final⟩)
      by_cases full : s=j
      · rw [full] at head
        exact ⟨Division.one ij ⟨value,Or.inl head⟩⟩
      have tail : t ≤ rank (V s j) := by
        rw [←value,←path.mul i s j is_.le sj]; exact rank_right _ _
      by_cases fall : rank (V s j)=t
      · obtain ⟨d⟩ := ih (j-s) (by omega) s j rfl (by omega) fall
        exact ⟨Division.cons is_ ⟨rs,Or.inl head⟩ d⟩
      · have rest := higher s j (by omega) (by omega)
        exact ⟨Division.one ij ⟨value,Or.inr (Or.inl ⟨s,head,Or.inl rest⟩)⟩⟩
  exact by_size (r-l) l r rfl lt rk

#print axioms partition
end WellNestedWordProblem.Factorization
