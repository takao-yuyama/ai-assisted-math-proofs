import WNExchangeAtoms
import WNExchangeMixed

/-! The equal-sign quadratic base of the mixed-equation induction. -/
namespace WellNestedWordProblem.Exchange.Quadratic
open WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Commuting WellNestedWordProblem.Exchange.Word
variable {X Y G T : Type} [Fintype X] [Fintype Y] [Group G]

theorem rectangle (a : Law X) (b : Law Y) (R : X → Y → ℝ) (pos : ∀ x y, 0 ≤ R x y) :
    (a.avg (fun x => b.avg (R x)))^4 ≤
    a.avg (fun x => b.avg (fun y => a.avg (fun x' => b.avg (fun y' =>
      (R x y * R x' y)*(R x y'*R x' y'))))) := by
  let S (p : X × X) (y : Y) := R p.1 y * R p.2 y
  have first : (a.avg (fun x => b.avg (R x)))^2 ≤
      (a.prod a).avg (fun p => b.avg (S p)) := by
    rw [show a.avg (fun x => b.avg (R x)) = b.avg (fun y => a.avg (fun x => R x y)) from mean_swap ..]
    rw [show (a.prod a).avg (fun p => b.avg (S p)) = b.avg (fun y => (a.prod a).avg (fun p => S p y))
      from mean_swap ..]
    refine (square b _ (fun y => avg_pos _ (fun x => pos x y))).trans_eq ?_
    congr 1; funext y; exact independent_square a _
  have hpos (p : X × X) : 0 ≤ b.avg (S p) := avg_pos _ (fun y => mul_nonneg (pos _ _) (pos _ _))
  calc
    _ = ((a.avg (fun x => b.avg (R x)))^2)^2 := by rw [←pow_mul]
    _ ≤ ((a.prod a).avg (fun p => b.avg (S p)))^2 := pow_le_pow_left₀ (sq_nonneg _) first _
    _ ≤ (a.prod a).avg (fun p => (b.avg (S p))^2) := square _ _ hpos
    _ = (a.prod a).avg (fun p => (b.prod b).avg (fun q => S p q.1*S p q.2)) := by
      congr 1; funext p; exact independent_square b _
    _ = _ := by
      simp only [avg_prod]; congr 1; funext x
      exact mean_swap a.atom b.atom (fun x' y => b.avg (fun y' => S (x,x') y*S (x,x') y'))

def quad (c z : G) := z*c*z

private theorem inverted {x d c : G} (h : quad c (d*x) = quad c x) :
    WellNestedWordProblem.Exchange.Mixed.conjugate (x*c) d = d⁻¹ := by
  calc
    _ = d⁻¹ * (quad c (d*x) * (quad c x)⁻¹) := by simp [quad,WellNestedWordProblem.Exchange.Mixed.conjugate,mul_assoc]
    _ = _ := by simp [h]

theorem four_commute (u v w c : G) (hu : quad c (u*w) = quad c w)
    (hv : quad c (v*w) = quad c w) (huv : quad c ((u*v)*w) = quad c w) : Commute u v := by
  have prod : WellNestedWordProblem.Exchange.Mixed.conjugate (w*c) (u*v) =
      WellNestedWordProblem.Exchange.Mixed.conjugate (w*c) u * WellNestedWordProblem.Exchange.Mixed.conjugate (w*c) v := by
    simp [WellNestedWordProblem.Exchange.Mixed.conjugate,mul_assoc]
  rw [inverted hu,inverted hv,inverted huv] at prod
  exact inv_injective (by simpa using prod : (u*v)⁻¹ = (v*u)⁻¹)

omit [Fintype X] [Fintype Y] in
theorem square_test (f : X → G) (h : Y → G) (c y : G) (x x' : X) (j j' : Y)
    (ok : quad c (f x*h j) = y) (okx : quad c (f x'*h j) = y)
    (okj : quad c (f x*h j') = y) (okxy : quad c (f x'*h j') = y) :
    Commute (f x'*(f x)⁻¹) (WellNestedWordProblem.Exchange.Mixed.conjugate (f x) (h j'*(h j)⁻¹)) := by
  apply four_commute _ _ (f x*h j) c
  · simpa [mul_assoc] using okx.trans ok.symm
  · simpa [WellNestedWordProblem.Exchange.Mixed.conjugate,mul_assoc] using okj.trans ok.symm
  · simpa [WellNestedWordProblem.Exchange.Mixed.conjugate,mul_assoc] using okxy.trans ok.symm

omit [Group G] in
theorem injective_atoms (a : Law X) (f : X → G) (q : G → G) (inj : Function.Injective q) (δ : ℝ)
    (hδ : 0 ≤ δ) (bound : ∀ g, mass a f g ≤ δ) (t : G) :
    mass a (fun x => q (f x)) t ≤ δ := by
  classical
  by_cases hit : ∃ z, q z = t
  · obtain ⟨z,rfl⟩ := hit; simpa [mass,chance,inj.eq_iff] using bound z
  · have none (x : X) : q (f x) ≠ t := fun h => hit ⟨_,h⟩
    simpa [mass,chance,Law.avg,mean,none] using hδ

theorem quadratic_same_of_grid [Finite T] [Nonempty T] (e : T → G)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] (a : Law X) (b : Law Y)
      (f : X → G) (g : Y → G) (c y : G) (mark : T) (d : Nat) (δ : ℝ), e mark = 1 →
    (∀ x j t, t ∈ Set.range (fun x' => f x'*(f x)⁻¹) ∪
        Set.range (fun j' => WellNestedWordProblem.Exchange.Mixed.conjugate (f x) (g j'*(g j)⁻¹)) →
      ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t ∧ value e n=t⁻¹) →
    0 ≤ δ → (∀ t, mass a f t ≤ δ) → (∀ t, mass b g t ≤ δ) →
    (a.avg (fun x => chance b (fun j => quad c (f x * g j) = y))) ^ power ≤
      (factor k D (cells*(1+2*d)) : ℝ)*δ := by
  classical
  obtain ⟨p,cells,k,D,hp,main⟩ := commuting_samples_of_grid e gridLaw
  refine ⟨4*p,cells,k,D,Nat.mul_pos (by decide) hp,?_⟩
  intro X Y ix iy nx a b f g c y mark d δ hm spell hδ af bg
  let S (x : X) (j : Y) : ℝ := if quad c (f x*g j) = y then 1 else 0
  let U (x x' : X) := f x'*(f x)⁻¹
  let V (x : X) (j j' : Y) := WellNestedWordProblem.Exchange.Mixed.conjugate (f x) (g j'*(g j)⁻¹)
  let Q (x : X) (j : Y) := a.avg (fun x' => chance b (fun j' => Commute (U x x') (V x j j')))
  have qpos (x : X) (j : Y) : 0 ≤ Q x j := avg_pos _ (fun x' => avg_pos _ (fun j' => by split <;> norm_num))
  have corners (x x' : X) (j j' : Y) :
      (S x j*S x' j)*(S x j'*S x' j') ≤ (if Commute (U x x') (V x j j') then 1 else 0 : ℝ) := by
    by_cases h₁ : quad c (f x*g j) = y <;> by_cases h₂ : quad c (f x'*g j) = y <;>
      by_cases h₃ : quad c (f x*g j') = y <;> by_cases h₄ : quad c (f x'*g j') = y <;>
      simp only [S,h₁,h₂,h₃,h₄,ite_true,ite_false,zero_mul,mul_zero,one_mul] <;>
      first | simp [U,V,square_test f g c y x x' j j' h₁ h₂ h₃ h₄] | split <;> norm_num
  have big : (a.avg (fun x => b.avg (S x)))^4 ≤ a.avg (fun x => b.avg (Q x)) := by
    apply (rectangle a b S (fun x j => by dsimp [S]; split <;> norm_num)).trans
    exact avg_mono a (fun x => avg_mono b (fun j => avg_mono a (fun x' => avg_mono b (fun j' => corners x x' j j'))))
  have inner (x : X) (j : Y) : Q x j ^ p ≤ (factor k D (cells*(1+2*d)) : ℝ)*δ := by
    apply main X Y a b (U x) (V x j) mark d δ hm (spell x j) hδ
    · exact injective_atoms a f _ (fun _ _ eq => mul_right_cancel eq) δ hδ af
    · apply injective_atoms b g (fun z => WellNestedWordProblem.Exchange.Mixed.conjugate (f x) (z*(g j)⁻¹)) _ δ hδ bg
      intro z z' eq
      exact mul_right_cancel (mul_left_cancel (mul_right_cancel eq))
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (avg_pos _ (fun x => avg_pos _ (fun j => by dsimp [S]; split <;> norm_num))) 4) big p).trans ?_
  refine (pow_mean_le a.nonneg a.total (fun x => avg_pos b (qpos x)) p).trans ?_
  apply chance_bound
  intro x
  exact (pow_mean_le b.nonneg b.total (qpos x) p).trans (chance_bound b _ (inner x))

theorem quadratic_same [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] (a : Law X) (b : Law Y)
      (f : X → G) (g : Y → G) (c y : G) (mark : T) (d : Nat) (δ : ℝ), e mark = 1 →
    (∀ x j t, t ∈ Set.range (fun x' => f x'*(f x)⁻¹) ∪
        Set.range (fun j' => WellNestedWordProblem.Exchange.Mixed.conjugate (f x) (g j'*(g j)⁻¹)) →
      ∃ p n : List T, p.length=d ∧ n.length=d ∧ value e p=t ∧ value e n=t⁻¹) →
    0 ≤ δ → (∀ t, mass a f t ≤ δ) → (∀ t, mass b g t ≤ δ) →
    (a.avg (fun x => chance b (fun j => quad c (f x * g j) = y))) ^ power ≤
      (factor k D (cells*(1+2*d)) : ℝ)*δ :=
  quadratic_same_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn)

#print axioms four_commute
#print axioms quadratic_same
end WellNestedWordProblem.Exchange.Quadratic
