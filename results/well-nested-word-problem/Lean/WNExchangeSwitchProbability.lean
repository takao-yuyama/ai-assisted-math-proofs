import WNExchangeAtoms
import WNExchangeSwitches

/-! Switching-coefficient bounds averaged with the original coefficient law.
Arbitrarily correlated target values may depend on the outside sample. -/
namespace WellNestedWordProblem.Exchange.SwitchProbability
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Switches WellNestedWordProblem.Exchange.Mixed
variable {H X Y Z G : Type} [Fintype H] [Fintype X] [Fintype Y] [Fintype Z] [Group G]

/-- An average bound on the largest conditional atom, expressed using every
possible choice of targets. The group itself need not be finite. -/
def ConditionalAtomBound (h : Law H) (a : Law X) (F : H→X→G) (δ : ℝ) :=
  ∀ target : H→G, h.avg (fun s => chance a (fun x => F s x=target s)) ≤ δ

omit [Group G] in
theorem congruent (h : Law H) (a : Law X) (F J : H→X→G) (δ : ℝ)
    (same : ∀ s x, F s x = J s x) (bound : ConditionalAtomBound h a F δ) : ConditionalAtomBound h a J δ := by
  intro goal
  simpa only [←same] using bound goal

theorem random_translate (h : Law H) (a : Law X) (F : H→X→G) (δ : ℝ)
    (bound : ConditionalAtomBound h a F δ) (left right : H→G) :
    ConditionalAtomBound h a (fun s x => left s * F s x * right s) δ := by
  classical
  intro goal
  have same (s x) : left s * F s x * right s=goal s ↔ F s x=(left s)⁻¹*goal s*(right s)⁻¹ := by
    constructor
    · intro eq; rw [←eq]; group
    · intro eq; rw [eq]; group
  simpa only [same] using bound (fun s => (left s)⁻¹*goal s*(right s)⁻¹)

omit [Group G] in
theorem forget (h : Law H) (a : Law X) (F : H→X→G) (δ : ℝ) (bound : ConditionalAtomBound h a F δ) :
    ∀ g, mass (h.prod a) (fun p => F p.1 p.2) g ≤ δ := by
  intro g; simpa only [mass,chance,avg_prod] using bound (fun _ => g)

omit [Fintype Y] in
/-- Fixing one auxiliary value leaves the original law of the grammar
coefficients. Then the remaining auxiliary reads precisely the gap word. -/
theorem gap_bound (h : Law H) (a : Law X) (v : Y→G) (u : X→G) (row c c' : H→G)
    (mid : H→List (G×Bool)) (sign : Bool) (y : Y) (δ : ℝ)
    (est : ConditionalAtomBound h a (fun s x => WellNestedWordProblem.Exchange.Mixed.read (u x) (gap sign (v y) (row s) (c s) (c' s) (mid s))) δ) :
    ConditionalAtomBound h a (fun s x => connector (if sign then u x else v y) (row s)
      (if sign then v y else u x) (c s) (c' s) sign (!sign) (mid s)) δ := by
  apply congruent _ _ _ _ _ _ est
  intro s x
  cases sign with
  | false => exact gap_read false (v y) (row s) (u x) (c s) (c' s) (mid s)
  | true => exact gap_read true (u x) (row s) (v y) (c s) (c' s) (mid s)

omit [Fintype Y] in
/-- Both copies of the auxiliary pair use the same original coefficients.
The new left multiplier may depend on them. The largest conditional atom
estimate survives, as does averaging over the two independent frozen copies. -/
theorem central_bound (h : Law H) (a : Law X) (v : Y→G) (u : X→G) (row c : H→G)
    (mid : H→List (G×Bool)) (sign : Bool) (y : Y) (left : H→G) (δ : ℝ)
    (est : ConditionalAtomBound h a (fun s x => WellNestedWordProblem.Exchange.Mixed.read (u x) (centralWord (row s) (v y) (c s) sign (mid s))) δ) :
    ConditionalAtomBound h a (fun s x => (left s)⁻¹*central (row s) (u x) (v y) (c s) sign (mid s)) δ := by
  have cb := congruent h a _ _ δ (fun s x => central_read (row s) (u x) (v y) (c s) sign (mid s)) est
  simpa only [mul_one] using random_translate h a _ δ cb (fun s => (left s)⁻¹) (fun _ => 1)

omit [Group G] in
theorem average_frozen (h : Law H) (a : Law X) (q : Law Z) (F : Z→H→X→G) (δ : ℝ)
    (est : ∀ z, ConditionalAtomBound h a (F z) δ) :
    ConditionalAtomBound (q.prod h) a (fun p x => F p.1 p.2 x) δ := by
  intro goal
  rw [avg_prod]
  exact chance_bound q δ (fun z => est z (fun s => goal (z,s)))

#print axioms central_bound
#print axioms gap_bound
end WellNestedWordProblem.Exchange.SwitchProbability
