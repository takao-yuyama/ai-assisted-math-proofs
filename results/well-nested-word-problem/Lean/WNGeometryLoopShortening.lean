import WNGeometryRips

/-! Quantitative Dehn shortening for arbitrary finite loops in a graph
with four-point hyperbolicity. No bound on valence is required. -/
namespace WellNestedWordProblem.Geometry.LoopShortening
variable {V : Type}

/-- A positive closed edge path always admits a strictly shorter chord
across some cyclic segment of at most 2(C+1) edges. -/
theorem short_chord (D : Distance V) (C : Nat) (hyp : Rips.FourPoint D C)
    (g : Nat→V) (n : Nat) (positive : 0<n) (period : ∀ i, g (i+n)=g i)
    (unit : ∀ i, D.d (g i) (g (i+1))≤1) :
    ∃ start len, start<n ∧ 0<len ∧ len≤n ∧ len≤2*(C+1) ∧ D.d (g start) (g (start+len))<len := by
  have periods (i j : Nat) : g (i+j*n)=g i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]
  have atMod (i : Nat) : g (i%n)=g i := by
    have h := periods (i%n) (i/n)
    rw [Nat.mul_comm,Nat.mod_add_div] at h
    exact h.symm
  have upper (i k : Nat) : D.d (g i) (g (i+k))≤k := by
    induction k with
    | zero => simp [D.refl]
    | succ k ih =>
      have tr := D.triangle (g i) (g (i+k)) (g (i+k+1))
      have step := unit (i+k)
      exact Nat.le_trans tr (Nat.add_le_add ih step)
  let s := C+1
  by_cases small : n≤2*s
  · exact ⟨0,n,positive,positive,Nat.le_refl _,small,by simp only [Nat.zero_add]; rw [show g n=g 0 by simpa using period 0,D.refl]; exact positive⟩
  apply Classical.byContradiction
  intro none
  have exactDouble (i : Nat) : D.d (g i) (g (i+2*s))=2*s := by
    have weak := upper i (2*s)
    apply Classical.byContradiction
    intro diff
    have shorter : D.d (g i) (g (i+2*s))<2*s := by omega
    have slide : g (i%n+2*s)=g (i+2*s) := by
      have h := periods (i%n+2*s) (i/n)
      have eq : i%n+2*s+(i/n)*n=i+2*s := by
        rw [Nat.mul_comm (i/n) n]; have e:=Nat.mod_add_div i n; omega
      rw [eq] at h
      exact h.symm
    exact none ⟨i%n,2*s,Nat.mod_lt _ positive,by dsimp [s]; omega,by omega,Nat.le_refl _,
      by rwa [atMod i,slide]⟩
  have half (i : Nat) : D.d (g i) (g (i+s))=s := by
    have first := upper i s
    have second := upper (i+s) s
    have tr := D.triangle (g i) (g (i+s)) (g ((i+s)+s))
    rw [show i+s+s=i+2*s by omega] at second tr
    rw [exactDouble] at tr
    omega
  let a (j : Nat) := g (j*s)
  have edge (j : Nat) : D.d (a j) (a (j+1))=s := by simpa [a,Nat.succ_mul] using half (j*s)
  have skip (j : Nat) : D.d (a j) (a (j+2))=2*s := by simpa [a,Nat.add_mul] using exactDouble (j*s)
  have growth (j : Nat) : D.d (a 0) (a j) < D.d (a 0) (a (j+1)) := by
    induction j with
    | zero => rw [D.refl,edge 0]; dsimp [s]; omega
    | succ j ih =>
      have f := hyp (a j) (a (j+2)) (a 0) (a (j+1))
      rw [skip,D.symm (a (j+2)) (a (j+1)),edge (j+1),edge j,D.symm (a j) (a 0)] at f
      change D.d (a 0) (a (j+1)) < D.d (a 0) (a (j+2))
      have size : s=C+1 := rfl
      omega
  have far : 0<D.d (a 0) (a n) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (growth m)
  have eq : a n=a 0 := by
    dsimp [a]
    rw [Nat.zero_mul,Nat.mul_comm n s]
    simpa using periods 0 s
  rw [eq,D.refl] at far
  omega

#print axioms short_chord
end WellNestedWordProblem.Geometry.LoopShortening
