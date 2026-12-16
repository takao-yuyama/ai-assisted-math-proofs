import WNBallProductGrowth
import WNGrowthIteration
import WNRelativeGrowth

/-! Local polynomial growth may start with a different degree and constant
on every finite subset. One grammar cut and iteration make the bound on
ambient relative balls uniform over all these subgroups. -/
namespace WellNestedWordProblem.LocalGrowth
open PolynomialGrowth WNPlane WellNestedWordProblem.BallProductGrowth
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open scoped Pointwise
attribute [local instance] projectInstance
variable {G T : Type} [Group G]

theorem powers_in_ball [DecidableEq G] {S : Set G} {Y : Finset G} {d : Nat}
    (mem : (Y : Set G) ⊆ cayleyBall S d) (n : Nat) : (↑(Y^n) : Set G) ⊆ cayleyBall S (d*n) := by
  induction n with
  | zero => simpa using (one_mem_cayleyBall S 0)
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hx
    simpa only [Nat.mul_succ] using mul_mem_cayleyBall S (ih hu) (mem hv)

/-- For each finite subset, its powers are bounded by a polynomial whose
coefficient and degree may depend on the subset. -/
def LocallyPolynomial (H : Subgroup G) [DecidableEq G] : Prop :=
  ∀ Y : Finset G, (Y:Set G) ⊆ H → ∃ a : ℝ, ∃ e : Nat, 0≤a ∧ ∀ n : Nat, 0<n →
    ((Y^n).card:ℝ) ≤ a*(n:ℝ)^e

theorem uniform_relative [DecidableEq G] {ev : T→G} (m : Marking ev)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (S : Set G) (sf : S.Finite) :
    ∃ C p : Nat, ∀ H : Subgroup G, LocallyPolynomial H → ∀ d,
      (cayleyBall S d ∩ (H:Set G)).ncard ≤ C*(d+1)^p := by
  classical
  obtain ⟨q,C,p,hq,hC,cut⟩ := ball_product_bound m wn S sf
  refine ⟨C*q^p,p,?_⟩
  intro H grow d
  let F := (finite_cayleyBall sf d).inter_of_left (H:Set G)
  let Y := F.toFinset
  have in_ball : (Y:Set G)⊆cayleyBall S d := by simp [Y]
  have in_H : (Y:Set G)⊆H := by simp [Y]
  obtain ⟨a,e,ha,upper⟩ := grow Y in_H
  let f (j : Nat) : ℝ := (Y^(q^j)).card
  let c : ℝ := (C:ℝ)*(d+1:Nat)^p
  let r : ℝ := (q:ℝ)^p
  have qpos : 0<q := by omega
  have power (j : Nat) : (q^j)^p=(q^p)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have recurrence (j : Nat) : f j^2 ≤ c*r^j*f (j+1) := by
    have step := cut (Y^(q^j)) (d*(q^j)) (powers_in_ball in_ball _)
    rw [←pow_mul,←pow_succ] at step
    have scale : d*q^j+1 ≤ (d+1)*q^j := by
      rw [Nat.add_mul,Nat.one_mul]
      have := Nat.pow_pos (n:=j) qpos
      omega
    have maj := step.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C (Nat.pow_le_pow_left scale p)))
    rw [mul_pow,power] at maj
    dsimp [f,c,r]
    push_cast
    exact_mod_cast (by simpa only [Nat.mul_assoc] using maj :
      (Y^(q^j)).card^2 ≤ C*(d+1)^p*(q^p)^j*(Y^(q^(j+1))).card)
  have c1 : 1≤c := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hC)
    (one_le_pow₀ (by exact_mod_cast (show 1≤d+1 by omega)))
  have r1 : 1≤r := one_le_pow₀ (by exact_mod_cast (show 1≤q by omega))
  have h := WellNestedWordProblem.GrowthIteration.dyadic f c1 r1 (by intro j; dsimp [f]; positivity) recurrence (by
    refine ⟨a,(q:ℝ)^e,ha,by positivity,?_⟩
    intro j
    have eq : ((q:ℝ)^j)^e=((q:ℝ)^e)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    simpa [f,Nat.cast_pow,eq] using upper (q^j) (Nat.pow_pos qpos))
  have card : (cayleyBall S d ∩ (H:Set G)).ncard=Y.card := Set.ncard_eq_toFinset_card _ F
  rw [card]
  dsimp [f,c,r] at h
  simp only [pow_one] at h
  have natH : Y.card≤C*(d+1)^p*q^p := by exact_mod_cast h
  exact natH.trans_eq (by ring)

theorem relative_of_local [DecidableEq G] {ev : T→G} (m : Marking ev)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) {S : Set G}
    (sf : S.Finite) {H : Subgroup G} (loc : LocallyPolynomial H) : RelativePolynomial S H := by
  obtain ⟨C,p,all⟩ := uniform_relative m wn S sf
  exact ⟨C,p,all H loc⟩

#print axioms uniform_relative
end WellNestedWordProblem.LocalGrowth
