import Std

/-! Integer probes which annihilate a bounded number of linear conditions.
Disjoint supports avoid any dependence on a linear algebra library. -/

namespace WellNestedWordProblem.SurfaceMCFG

abbrev Probe := Nat → Int

def mix (a : Int) (u : Probe) (b : Int) (v : Probe) : Probe :=
  fun i => a*u i - b*v i

structure Form where
  eval : Probe → Int
  linear : ∀ a u b v, eval (mix a u b v) = a*eval u - b*eval v

def Supported (q : Probe) (lo hi : Nat) : Prop :=
  ∀ i, i<lo ∨ hi≤i → q i=0

theorem annihilator (forms : List Form) (lo : Nat) :
    ∃ q : Probe, Supported q lo (lo+2^forms.length) ∧
      (∃ i, lo≤i ∧ i<lo+2^forms.length ∧ q i≠0) ∧
      ∀ f∈forms, f.eval q=0 := by
  induction forms generalizing lo with
  | nil =>
    refine ⟨fun i => if i=lo then 1 else 0, ?_, ⟨lo, by omega, by simp, by simp⟩, by simp⟩
    intro i hi
    simp at hi
    simp [show i≠lo by omega]
  | cons f fs ih =>
    let n := 2^fs.length
    obtain ⟨u,us,⟨i,il,ir,ui⟩,uz⟩ := ih lo
    obtain ⟨v,vs,⟨j,jl,jr,vj⟩,vz⟩ := ih (lo+n)
    change Supported u lo (lo+n) at us
    change Supported v (lo+n) (lo+n+n) at vs
    change i<lo+n at ir
    change j<lo+n+n at jr
    rw [List.length_cons,Nat.pow_succ,Nat.mul_two]
    change ∃ q, Supported q lo (lo+(n+n)) ∧
      (∃ i, lo≤i ∧ i<lo+(n+n) ∧ q i≠0) ∧ _
    have up (k : Nat) (hk : k<lo ∨ lo+(n+n)≤k) : u k=0 := us k (by omega)
    have vp (k : Nat) (hk : k<lo ∨ lo+(n+n)≤k) : v k=0 := vs k (by omega)
    by_cases fu : f.eval u=0
    · exact ⟨u, up, ⟨i, il, by omega, ui⟩, by simpa [fu] using uz⟩
    by_cases fv : f.eval v=0
    · exact ⟨v, vp, ⟨j, by omega, by omega, vj⟩, by simpa [fv] using vz⟩
    refine ⟨mix (f.eval v) u (f.eval u) v, ?_, ⟨i,il,by omega,?_⟩, ?_⟩
    · intro k hk
      simp [mix,up k hk,vp k hk]
    · have vi := vs i (Or.inl ir)
      simp [mix,vi,Int.mul_ne_zero fv ui]
    · intro h hh
      rcases List.mem_cons.mp hh with e | rest
      · subst h
        rw [f.linear,Int.mul_comm (f.eval v) (f.eval u),Int.sub_self]
      · simp [h.linear,uz h rest,vz h rest]

def energy (q : Probe) : Nat → Int
  | 0 => 0
  | n+1 => energy q n + q n * q n

private theorem square_nonneg (x : Int) : 0≤x*x := by
  simpa [Int.pow_succ] using Int.sq_nonneg x

theorem energy_nonneg (q : Probe) (g : Nat) : 0≤energy q g := by
  induction g with
  | zero => change (0 : Int)≤0; decide
  | succ n ih =>
    exact Int.add_nonneg ih (square_nonneg _)

theorem energy_positive {q : Probe} {i g : Nat} (lt : i<g) (nz : q i≠0) :
    0<energy q g := by
  induction g with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · subst i
      have h := energy_nonneg q n
      have hn : 0<q n * q n := by
        rcases Int.lt_or_gt_of_ne nz with neg | pos
        · exact Int.mul_pos_of_neg_of_neg neg neg
        · exact Int.mul_pos pos pos
      change 0<energy q n + q n*q n
      omega
    · have h := ih (by omega)
      have sq := square_nonneg (q n)
      change 0<energy q n + q n*q n
      omega

theorem positive_probe (forms : List Form) {g : Nat} (room : 2^forms.length≤g) :
    ∃ q, 0<energy q g ∧ ∀ f∈forms, f.eval q=0 := by
  obtain ⟨q,_,⟨i,_,hi,nz⟩,kills⟩ := annihilator forms 0
  exact ⟨q,energy_positive (by omega) nz,kills⟩

end WellNestedWordProblem.SurfaceMCFG
