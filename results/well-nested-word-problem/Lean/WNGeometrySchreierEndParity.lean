import WNGeometrySchreierPowerMaps
import WNGraphFiniteQuotientEnds
import WNGraphSwappedCuts

/-! Relative ends in the covers of different positive powers. In the
surface-type case, a generator that exchanges the two ends of a cyclic
cover has two relative ends exactly at its even positive powers. -/
namespace WellNestedWordProblem.Geometry.Schreier

open Set WellNestedWordProblem.GraphEnds
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G}

theorem nontrivial_end_of_positive_power (m : Marking ev) (a : G) {n : ℕ} (positive : 0 < n)
    (ends : Nontrivial (graph m a).end) : Nontrivial (graph m (a^n)).end := by
  let _ := graphLocallyFinite m a
  let _ := graphLocallyFinite m (a^n)
  obtain ⟨A,cut⟩ := finite_cut_of_nontrivial_end ends
  exact nontrivial_end_of_finite_cut (graph_preconnected m (a^n))
    (cut.pullback_of_finite_fibers (quotientOfPower a (a^n) n rfl) (quotientOfPower_surjective rfl)
      (finite_preimage_quotientOfPower rfl positive) (fun adj => quotientOfPower_map_edge m rfl adj))

/-- The finite quotient associated to a power preserves two distinct
ends just when its deck generator preserves the sides of a finite cut
up to a finite change. -/
theorem nontrivial_end_iff_powerDeck_preserves_cut (m : Marking ev) {a b : G} {n : ℕ} (power : b = a^n)
    (positive : 0 < n) (noThree : ¬ ∃ e : Fin 3 → (graph m b).end, Function.Injective e)
    {A : Set (Vertex b)} (cut : FiniteCut (graph m b) A) :
    Nontrivial (graph m a).end ↔ FiniteDifference A (powerDeck a b n power ⁻¹' A) := by
  let _ := graphLocallyFinite m a
  let _ := graphLocallyFinite m b
  exact nontrivial_end_iff_deck_preserves_cut (graph_preconnected m b) (graph_preconnected m a)
    noThree cut (quotientOfPower a b n power) (powerDeck a b n power) n
    (quotientOfPower_surjective power) (finite_preimage_quotientOfPower power positive)
    (fun adj => quotientOfPower_map_edge m power adj) (fun adj => quotientOfPower_lift_edge m power adj)
    (powerDeck_quotientOfPower power) (fun eq => quotientOfPower_fiber_orbit power positive eq)

/-- If the cyclic subgroup has at most one relative end and some
positive power has two, exactly the positive even powers have two.
The hypothesis of at most two ends is imposed in all positive-power
covers. -/
theorem nontrivial_end_positive_power_iff_even (m : Marking ev) (a : G)
    (noThree : ∀ k : ℕ, 0 < k → ¬ ∃ e : Fin 3 → (graph m (a^k)).end, Function.Injective e)
    (one : ¬ Nontrivial (graph m a).end)
    (somePower : ∃ k : ℕ, 0 < k ∧ Nontrivial (graph m (a^k)).end)
    {d : ℕ} (positive : 0 < d) :
    Nontrivial (graph m (a^d)).end ↔ Even d := by
  obtain ⟨n,pn,ends⟩ := somePower
  let N := d*n
  let b := a^N
  have pN : 0 < N := Nat.mul_pos positive pn
  have top : Nontrivial (graph m b).end := by
    have eq : b = (a^n)^d := by dsimp [b,N]; rw [mul_comm d n,pow_mul]
    exact eq.symm ▸ nontrivial_end_of_positive_power m (a^n) positive ends
  let _ := graphLocallyFinite m b
  obtain ⟨A,cut⟩ := finite_cut_of_nontrivial_end top
  let e := powerDeck a b N rfl
  have few : ¬ ∃ f : Fin 3 → (graph m b).end, Function.Injective f := noThree N pN
  have root := nontrivial_end_iff_powerDeck_preserves_cut m (show b = a^N from rfl) pN few cut
  have moved : FiniteCut (graph m b) (e ⁻¹' A) :=
    cut.pullback_of_finite_fibers e e.surjective (fun _ h => h.preimage e.injective.injOn)
      (fun adj => Or.inr (powerDeck_map_edge m rfl adj))
  have swaps : FiniteDifference (e ⁻¹' A) Aᶜ :=
    (moved.same_or_complement (graph_preconnected m b) few cut).resolve_left
      (fun fixed => one (root.mpr fixed.symm))
  have intermediate := nontrivial_end_iff_powerDeck_preserves_cut m (show b = (a^d)^n from pow_mul ..) pn few cut
  have deckEq : e^d = powerDeck (a^d) b n (pow_mul ..) := powerDeck_pow_eq a d n
  rw [← deckEq] at intermediate
  exact intermediate.trans (finiteDifference_preimage_pow_iff_even cut.leftInfinite e swaps d)

/-- In the double cover of an orientation-reversing cyclic subgroup,
the deck involution exchanges the sides of an actual finite cut. -/
theorem exists_swapped_double_cut (m : Marking ev) (a : G)
    (live : Function.Injective (fun j : ℤ => a^j))
    (noThree : ¬ ∃ f : Fin 3 → (graph m (a^2)).end, Function.Injective f)
    (one : ¬ Nontrivial (graph m a).end) (two : Nontrivial (graph m (a^2)).end) :
    ∃ U : Set (Vertex (a^2)), FiniteCut (graph m (a^2)) U ∧ powerDeck a (a^2) 2 rfl ⁻¹' U = Uᶜ := by
  let _ := graphLocallyFinite m (a^2)
  let e := powerDeck a (a^2) 2 rfl
  let π := quotientOfPower a (a^2) 2 rfl
  obtain ⟨A,cut⟩ := finite_cut_of_nontrivial_end two
  have root := nontrivial_end_iff_powerDeck_preserves_cut m (show a^2 = a^2 from rfl) (by decide) noThree cut
  have moved : FiniteCut (graph m (a^2)) (e ⁻¹' A) :=
    cut.pullback_of_finite_fibers e e.surjective (fun _ h => h.preimage e.injective.injOn)
      (fun adj => Or.inr (powerDeck_map_edge m rfl adj))
  have swaps : FiniteDifference (e ⁻¹' A) Aᶜ :=
    (moved.same_or_complement (graph_preconnected m (a^2)) noThree cut).resolve_left
      (fun fixed => one (root.mpr fixed.symm))
  have onto : Function.Surjective π := quotientOfPower_surjective rfl
  choose representative hit using onto
  let select (x : Vertex (a^2)) := representative (π x)
  have constant (x : Vertex (a^2)) : select (e x) = select x := by
    change representative (π (e x)) = representative (π x)
    exact congrArg representative (powerDeck_quotientOfPower rfl x)
  have picked (x : Vertex (a^2)) : select x = x ∨ select x = e x := by
    have fibre : π x = π (select x) := (hit (π x)).symm
    obtain ⟨k,small,eq⟩ := quotientOfPower_fiber_orbit rfl (show (0 : ℕ) < 2 by decide) fibre
    have alternatives : k = 0 ∨ k = 1 := by omega
    change (e^k) x = select x at eq
    rcases alternatives with rfl | rfl
    · exact Or.inl (by simpa only [pow_zero,Equiv.Perm.one_apply] using eq.symm)
    · exact Or.inr (by simpa only [pow_one] using eq.symm)
  obtain ⟨U,cutU,exactSwap,_⟩ := cut.exists_swapped_of_finiteDifference e
    (powerDeck_double_involutive a) (powerDeck_double_ne live) select constant picked swaps
  exact ⟨U,cutU,exactSwap⟩

/-- The exact side exchange in a double cover characterizes the
orientation-reversing case among cyclic subgroups with at most two
relative ends in every positive-power cover. -/
theorem orientation_reversing_iff_swapped_double_cut (m : Marking ev) (a : G)
    (noThree : ∀ k : ℕ, 0 < k → ¬ ∃ f : Fin 3 → (graph m (a^k)).end, Function.Injective f)
    (live : Function.Injective (fun j : ℤ => a^j)) :
    (¬ Nontrivial (graph m a).end ∧ ∃ k : ℕ, 0 < k ∧ Nontrivial (graph m (a^k)).end) ↔
      ∃ U : Set (Vertex (a^2)), FiniteCut (graph m (a^2)) U ∧ powerDeck a (a^2) 2 rfl ⁻¹' U = Uᶜ := by
  have few := noThree 2 (by decide)
  constructor
  · rintro ⟨one,somePower⟩
    have two := (nontrivial_end_positive_power_iff_even m a noThree one somePower (show 0 < 2 by decide)).mpr ⟨1,rfl⟩
    exact exists_swapped_double_cut m a live few one two
  · rintro ⟨U,cut,swap⟩
    let _ := graphLocallyFinite m (a^2)
    refine ⟨fun ends => ?_,2,by decide,nontrivial_end_of_finite_cut (graph_preconnected m (a^2)) cut⟩
    have same := (nontrivial_end_iff_powerDeck_preserves_cut m (show a^2 = a^2 from rfl)
      (by decide) few cut).mp ends
    rw [swap] at same
    exact cut.leftInfinite same.finite_of_complement

end WellNestedWordProblem.Geometry.Schreier

#print axioms WellNestedWordProblem.Geometry.Schreier.nontrivial_end_positive_power_iff_even
#print axioms WellNestedWordProblem.Geometry.Schreier.exists_swapped_double_cut
#print axioms WellNestedWordProblem.Geometry.Schreier.orientation_reversing_iff_swapped_double_cut
