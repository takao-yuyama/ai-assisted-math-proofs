import WNGraphPairColorRuns
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type} [Fintype I]

def cutSize (w:Multiword I E) (c:Direction E→Bool) : ℕ := ∑i,changes c (w i)

private theorem parity (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d) (d p:Direction E) (l:List (Direction E)) :
    turns c d p l%2=if c p=c d then 0 else 1 := by
  induction l generalizing p with
  | nil => cases h:c p <;> cases k:c d <;> simp [turns,cut,inv,h,k]
  | cons a l ih =>
    rw [turns,Nat.add_mod,ih]
    cases h:c p <;> cases j:c a <;> cases k:c d <;> simp [cut,inv,h,j]

theorem even_changes (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d) (w:List (Direction E)) : changes c w%2=0 := by
  cases w with
  | nil => rfl
  | cons d ds => simpa only [changes,ite_true] using parity c inv d d ds

theorem uniform_of_zero (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d) (w:List (Direction E)) (z:changes c w=0) :
    ∃b,oneColor c b w := by
  cases w with
  | nil => exact ⟨false,by simp [oneColor]⟩
  | cons d l =>
    have le:=linear_le_cyclic c inv d d l
    have eq:switches c (c d) l=0 := Nat.le_zero.mp (z ▸ le)
    exact ⟨c d,oneColor_cons rfl (switch_zero c (c d) l eq)⟩

/-- A cut of at most two indexed turns either singles out a generator
that occurs at most twice in total, or is inverse-invariant. In the
second case all but at most one row lie on a single side. The remaining
row is conjugate to a product of one monochrome word on each side. -/
theorem sparse_cut [DecidableEq E] {w:Multiword I E} (min:Minimal w) (c:Direction E→Bool) (small:cutSize w c≤2) :
    (∃a:Direction E,∑i,multiplicity a (w i)≤2) ∨
      (∀d,c (opposite d)=c d) ∧ (∀i j,changes c (w i)≠0 → changes c (w j)≠0 → i=j) ∧
      (∀i,changes c (w i)=0 → ∃b,oneColor c b (w i)) ∧
      ∀i,∃b u v,oneColor c b u ∧ oneColor c (!b) v ∧ ∃g:FreeGroup E,eval (u++v)=g⁻¹*eval (w i)*g := by
  classical
  by_cases inv:∀d,c (opposite d)=c d
  · have each (i:I):changes c (w i)≤2 := (Finset.single_le_sum (fun j _=>Nat.zero_le (changes c (w j))) (Finset.mem_univ i)).trans small
    refine Or.inr ⟨inv,?_,fun i=>uniform_of_zero c inv (w i),fun i=>two_blocks c inv _ (each i)⟩
    intro i j pi pj
    by_contra ne
    have subs:=Finset.sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=Finset.univ)
      (by simp) (f:=fun k=>changes c (w k)) (fun k _ _=>Nat.zero_le _)
    simp [ne] at subs
    have evenI:=even_changes c inv (w i)
    have evenJ:=even_changes c inv (w j)
    dsimp [cutSize] at small
    omega
  · obtain ⟨a,ne⟩:=not_forall.mp inv
    cases h:c a
    · have yes:c (opposite a)=true := by cases eq:c (opposite a) <;> simp_all
      exact Or.inl ⟨opposite a,(cut_bound min c _ yes (by simpa using h)).trans small⟩
    · have no:c (opposite a)=false := by cases eq:c (opposite a) <;> simp_all
      exact Or.inl ⟨a,(cut_bound min c _ h no).trans small⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.sparse_cut
