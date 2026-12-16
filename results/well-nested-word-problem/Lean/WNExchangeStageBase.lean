import WNExchangeQuadratic
import WNExchangeRadius
import WNExchangeRandomEquation

/-! The first two degrees of the signed-chain induction with arbitrary
random targets. Spellings of all translated differences come directly from
the symmetric factor-radius assumptions. -/
namespace WellNestedWordProblem.Exchange.StageBase
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Quadratic WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Radius
open WellNestedWordProblem.Exchange.Commuting WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.RandomEquation
variable {X Y H G T : Type} [Fintype X] [Fintype Y] [Fintype H] [Group G]

theorem prod_chance (p : Law X) (q : Law Y) (P : X×Y→Prop) :
    chance (p.prod q) P=p.avg (fun x => chance q (fun y => P (x,y))) := by
  unfold chance
  exact avg_prod _ _ _

theorem linear (h : Law H) (p : Law X) (f : X→G) (b : Bool) (goal : H→G) (δ : ℝ)
    (atom : ∀z,mass p f z≤δ) :
    h.avg (fun i => chance p (fun x => signed b (f x)=goal i))≤δ := by
  apply chance_bound
  intro i
  cases b
  · exact (chance_mono p (fun _ eq => inv_eq_iff_eq_inv.mp eq)).trans (atom (goal i)⁻¹)
  · exact atom (goal i)

theorem mul_atom (p : Law X) (q : Law Y) (f : X→G) (g : Y→G) (δ : ℝ) (atom : ∀z,mass q g z≤δ) (v : G) :
    mass (p.prod q) (fun j => f j.1*g j.2) v≤δ := by
  rw [mass,prod_chance]
  apply chance_bound; intro x
  apply (chance_mono q (F:=fun y => g y=(f x)⁻¹*v) ?_).trans (atom _)
  intro y eq; rw [←eq]; simp

theorem equal_signs_of_grid [Finite T] [Nonempty T] (e : T→G) (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃ (power cells k D : Nat), 0<power ∧
    ∀ (X Y H : Type) [Fintype X] [Fintype Y] [Fintype H] [Nonempty X] (p : Law X) (q : Law Y) (h : Law H)
      (f : X→G) (g : Y→G) (c goal : H→G) (b : Bool) (mark : T) (w : Nat) (δ : ℝ),
    e mark=1 → (∀x,Radius e w (f x)) → (∀y,Radius e w (g y)) → 0≤δ →
    (∀ z,mass p f z≤δ) → (∀z,mass q g z≤δ) →
    (h.avg (fun i => chance (p.prod q) (fun j =>
      signed b (f j.1*g j.2)*c i*signed b (f j.1*g j.2)=goal i)))^power≤(factor k D (cells*(1+2*(4*w))) : ℝ)*δ := by
  obtain ⟨power,cells,k,D,hp,main⟩ := quadratic_same_of_grid e gridLaw
  refine ⟨power,cells,k,D,hp,?_⟩
  intro X Y H _ _ _ _ p q h f g c goal b mark w δ one fx gy pos af ag
  have rep (x : X) (y : Y) (t : G) (member : t∈Set.range (fun x' => f x'*(f x)⁻¹) ∪
      Set.range (fun y' => conjugate (f x) (g y'*(g y)⁻¹))) : Radius e (4*w) t := by
    rcases member with ⟨x',rfl⟩|⟨y',rfl⟩
    · exact ((fx x').mul (fx x).inv).mono (by omega)
    · exact (((fx x).mul ((gy y').mul (gy y).inv)).mul (fx x).inv).mono (by omega)
  have estimate (i : H) (c' z : G) := main X Y p q f g c' z mark (4*w) δ one
    (fun x y t mem => (rep x y t mem).padded mark one) pos af ag
  have flip (z a r : G) : z⁻¹*a*z⁻¹=r ↔ z*a⁻¹*z=r⁻¹ := by
    rw [←inv_inj (a:=z⁻¹*a*z⁻¹) (b:=r)]; simp [mul_assoc]
  refine (pow_mean_le h.nonneg h.total (fun i => avg_pos _ (fun j => by split <;> norm_num)) power).trans ?_
  apply chance_bound
  intro i
  cases b
  · have red := chance_mono (p.prod q) (E:=fun j => signed false (f j.1*g j.2)*c i*signed false (f j.1*g j.2)=goal i)
        (F:=fun j => quad (c i)⁻¹ (f j.1*g j.2)=(goal i)⁻¹) (fun j eq => (flip _ _ _).mp eq)
    have pow := pow_le_pow_left₀ (avg_pos _ (fun j => by split <;> norm_num)) red power
    rw [prod_chance] at pow
    exact pow.trans (estimate i (c i)⁻¹ (goal i)⁻¹)
  · change (chance (p.prod q) (fun j => quad (c i) (f j.1*g j.2)=goal i))^power≤_
    rw [prod_chance]; exact estimate i (c i) (goal i)

theorem equal_signs [Finite T] [Nonempty T] (e : T→G) (wn : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃ (power cells k D : Nat), 0<power ∧
    ∀ (X Y H : Type) [Fintype X] [Fintype Y] [Fintype H] [Nonempty X] (p : Law X) (q : Law Y) (h : Law H)
      (f : X→G) (g : Y→G) (c goal : H→G) (b : Bool) (mark : T) (w : Nat) (δ : ℝ),
    e mark=1 → (∀x,Radius e w (f x)) → (∀y,Radius e w (g y)) → 0≤δ →
    (∀ z,mass p f z≤δ) → (∀z,mass q g z≤δ) →
    (h.avg (fun i => chance (p.prod q) (fun j =>
      signed b (f j.1*g j.2)*c i*signed b (f j.1*g j.2)=goal i)))^power≤(factor k D (cells*(1+2*(4*w))) : ℝ)*δ :=
  equal_signs_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn)

theorem opposite_signs_of_grid [Finite T] [Nonempty T] (e : T→G) (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃ (power cells k D : Nat), 0<power ∧
    ∀ (X H : Type) [Fintype X] [Fintype H] [Nonempty X] (p : Law X) (h : Law H)
      (f : X→G) (c goal : H→G) (b : Bool) (mark : T) (w : Nat) (δ : ℝ),
    e mark=1 → (∀x,Radius e w (f x)) → (∀i,Radius e w (c i)) → 0≤δ →
    (∀z,mass p f z≤δ) → (∀z,mass h c z≤δ) →
    (h.avg (fun i => chance p (fun x => signed b (f x)*c i*signed (!b) (f x)=goal i)))^power ≤
      (factor k D (cells*(1+2*(2*w))) : ℝ)*δ := by
  obtain ⟨power,cells,k,D,hp,main⟩ := quadratic_opposite_of_grid e gridLaw
  refine ⟨power,cells,k,D,hp,?_⟩
  intro X H _ _ _ p h f c goal b mark w δ one fx cr pos af ac
  let F (x : X) := signed b (f x)
  have rad (x) : Radius e w (F x) := by cases b <;> first | exact fx x | exact (fx x).inv
  have small (z) : mass p F z≤δ := by
    cases b
    · exact (chance_mono p (fun _ eq => inv_eq_iff_eq_inv.mp eq)).trans (af z⁻¹)
    · exact af z
  have rep (t : G) (mem : t∈Set.range (fun s : X×X => (F s.1)⁻¹*F s.2) ∪ Set.range c) : Radius e (2*w) t := by
    rcases mem with ⟨s,rfl⟩|⟨i,rfl⟩
    · exact ((rad s.1).inv.mul (rad s.2)).mono (by omega)
    · exact (cr i).mono (by omega)
  have eq (x) : signed (!b) (f x)=(F x)⁻¹ := by cases b <;> simp [F,signed]
  simpa only [eq] using main X H p h F c goal mark (2*w) δ one
    (fun t mem => (rep t mem).padded mark one) pos small ac

theorem opposite_signs [Finite T] [Nonempty T] (e : T→G) (wn : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃ (power cells k D : Nat), 0<power ∧
    ∀ (X H : Type) [Fintype X] [Fintype H] [Nonempty X] (p : Law X) (h : Law H)
      (f : X→G) (c goal : H→G) (b : Bool) (mark : T) (w : Nat) (δ : ℝ),
    e mark=1 → (∀x,Radius e w (f x)) → (∀i,Radius e w (c i)) → 0≤δ →
    (∀z,mass p f z≤δ) → (∀z,mass h c z≤δ) →
    (h.avg (fun i => chance p (fun x => signed b (f x)*c i*signed (!b) (f x)=goal i)))^power ≤
      (factor k D (cells*(1+2*(2*w))) : ℝ)*δ :=
  opposite_signs_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn)

#print axioms linear
#print axioms equal_signs
#print axioms opposite_signs
end WellNestedWordProblem.Exchange.StageBase
