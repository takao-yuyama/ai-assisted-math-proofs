import WellNestedWordProblem.AnnulusSplitting.PatternParity
import WellNestedWordProblem.AnnulusSplitting.OneSidedTrack

/-! Crossing parity descends from the regular cover to the square cover.
For a noncoorientable pattern the intervening deck map switches colors. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSquareParity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩
local instance instTopologicalSpaceZModOfNatNat_wNAnnulusSquareParity : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscreteTopologyZModOfNatNat_wNAnnulusSquareParity : DiscreteTopology (ZMod 2) := ⟨rfl⟩

variable {V G P : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

local notation "D" => liftedGraph v (1 : G)
local notation "π(" a ")" => identityGraphToCoset v a

omit [Fintype V] in
private theorem identityGraphToCoset_translate_square (x : V × Geometry.Schreier.Vertex (1 : G)) :
    π(a ^ 2) (translateVertex a x) = doubleDeckVertex a (π(a ^ 2) x) := by
  obtain ⟨i, t⟩ := x
  induction t using Quotient.inductionOn
  rfl

omit [Fintype V] in
private theorem exists_descended_vertex_value
    (h : V × Geometry.Schreier.Vertex (1 : G) → ZMod 2) (b : G)
    (invariant : ∀ (k : ℤ) x, h (translateVertex (b ^ k) x) = h x) :
    ∃ H : V × Geometry.Schreier.Vertex b → ZMod 2, ∀ x, H (π(b) x) = h x := by
  let onto := identityGraphToCoset_surjective v b
  refine ⟨fun x => h (onto x).choose, fun x => ?_⟩
  obtain ⟨k, equal⟩ := same_fiber_translate ((onto (π(b) x)).choose_spec.symm)
  exact (congrArg h equal).trans (invariant k x)

omit [Fintype V] in
theorem eq_zero_or_one (q : ZMod 2) : q = 0 ∨ q = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) q

/-- A vertex coloring of the double cover realizes the whole parity cocycle.
Its change under the odd deck element is the sole possible period below. -/
theorem exists_square_potential [SimplyConnectedSpace (CosetCover v (1 : G))]
    (connected : (D).Preconnected) (base : V × Geometry.Schreier.Vertex (1 : G))
    (c : v.AdditiveCocycle (Geometry.Schreier.Vertex a) (ZMod 2)) :
    ∃ (μ : ZMod 2) (H : V × Geometry.Schreier.Vertex (a ^ 2) → ZMod 2),
      (∀ ⦃x y⦄, (liftedGraph v (a ^ 2)).Adj x y →
        c.value (powerGraphToCoset v a 2 x) (powerGraphToCoset v a 2 y) = H y - H x) ∧
      (∀ x, H (doubleDeckVertex a x) = H x + μ) ∧
      (μ = 0 → ∃ h : V × Geometry.Schreier.Vertex a → ZMod 2,
        ∀ ⦃x y⦄, (liftedGraph v a).Adj x y → c.value x y = h y - h x) := by
  let f : v.AdditiveCocycle (Geometry.Schreier.Vertex (1 : G)) (ZMod 2) :=
    { value := fun x y => c.value (π(a) x) (π(a) y)
      triangle := by
        intro i j k face t
        change c.value (i, identityCosetToCoset a t) (j, identityCosetToCoset a (rightAct _ t)) +
          c.value (j, identityCosetToCoset a (rightAct _ t)) (k, identityCosetToCoset a (rightAct _ t)) =
          c.value (i, identityCosetToCoset a t) (k, identityCosetToCoset a (rightAct _ t))
        simpa only [identityCosetToCoset_equivariant] using c.triangle face (identityCosetToCoset a t) }
  obtain ⟨h, along⟩ := f.exists_potential base
  have sameShift (k : ℤ) {x y : V × Geometry.Schreier.Vertex (1 : G)} (p : (D).Walk x y) :
      h (translateVertex (a ^ k) y) - h y = h (translateVertex (a ^ k) x) - h x := by
    induction p with
    | nil => rfl
    | @cons u w z edge p ih =>
      have before : c.value (π(a) u) (π(a) w) = h w - h u := along edge
      have after := along (translateVertex_adj (a ^ k) edge)
      change c.value (π(a) (translateVertex (a ^ k) u)) (π(a) (translateVertex (a ^ k) w)) = _ at after
      rw [project_translate, project_translate] at after
      rw [ih]
      linear_combination before - after
  let period : ℤ →+ ZMod 2 :=
    { toFun := fun k => h (translateVertex (a ^ k) base) - h base
      map_zero' := by rw [zpow_zero, translateVertex_one, sub_self]
      map_add' k l := by
        rw [zpow_add, translateVertex_mul]
        have first := sameShift k (connected base (translateVertex (a ^ l) base)).some
        linear_combination first }
  have changeBy (k : ℤ) (x : V × Geometry.Schreier.Vertex (1 : G)) :
      h (translateVertex (a ^ k) x) - h x = period k :=
    sameShift k (connected base x).some
  have evenPeriod (k : ℤ) : period (2 * k) = 0 := by
    rw [two_mul, map_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have evenInvariant (k : ℤ) (x : V × Geometry.Schreier.Vertex (1 : G)) :
      h (translateVertex ((a ^ 2) ^ k) x) = h x := by
    apply sub_eq_zero.mp
    have exponent : (a ^ (2 : ℕ)) ^ k = a ^ (2 * k) :=
      ((zpow_mul a (2 : ℤ) k).trans (congrArg (fun b : G => b ^ k) (zpow_natCast a 2))).symm
    rw [exponent, changeBy, evenPeriod]
  obtain ⟨H, pullback⟩ := exists_descended_vertex_value h (a ^ 2) evenInvariant
  refine ⟨period 1, H, ?_, ?_, ?_⟩
  · intro x y edge
    obtain ⟨u, rfl⟩ := identityGraphToCoset_surjective v (a ^ 2) x
    obtain ⟨w, lift, rfl⟩ := identityGraphToCoset_lift v (a ^ 2) edge
    rw [powerGraphToCoset_identity, powerGraphToCoset_identity, pullback, pullback]
    exact along lift
  · intro x
    obtain ⟨u, rfl⟩ := identityGraphToCoset_surjective v (a ^ 2) x
    rw [← identityGraphToCoset_translate_square, pullback, pullback]
    have shift := changeBy 1 u
    rw [zpow_one] at shift
    linear_combination shift
  · intro zero
    have zeroPeriod (k : ℤ) : period k = 0 := by
      simpa only [Int.zsmul_eq_mul, mul_one, zero, zsmul_zero] using map_zsmul period k (1 : ℤ)
    obtain ⟨H₀, pullback₀⟩ := exists_descended_vertex_value h a (fun k x =>
      sub_eq_zero.mp ((changeBy k x).trans (zeroPeriod k)))
    refine ⟨H₀, fun {x y} edge => ?_⟩
    obtain ⟨u, rfl⟩ := identityGraphToCoset_surjective v a x
    obtain ⟨w, lift, rfl⟩ := identityGraphToCoset_lift v a edge
    rw [pullback₀, pullback₀]
    exact along lift

/-- The square coloring of a one-sided normal pattern is switched by the
deck transformation induced by the original generator. -/
theorem exists_exchanged_square_coloring [SimplyConnectedSpace (CosetCover v (1 : G))]
    [Finite P] (connected : (D).Preconnected) (base : V × Geometry.Schreier.Vertex (1 : G))
    (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (bad : s.Noncoorientable) (injective : Function.Injective s.edge) :
    ∃ H : V × Geometry.Schreier.Vertex (a ^ 2) → ZMod 2,
      (∀ ⦃x y⦄, (liftedGraph v (a ^ 2)).Adj x y →
        patternParity s (powerGraphToCoset v a 2 x) (powerGraphToCoset v a 2 y) = H y - H x) ∧
      ∀ x, H (doubleDeckVertex a x) = H x + 1 := by
  obtain ⟨μ, H, along, shifts, descends⟩ := exists_square_potential connected base (patternParityCocycle s injective)
  have nonzero : μ ≠ 0 := by
    intro zero
    obtain ⟨h, potential⟩ := descends zero
    exact bad (exists_coorientation_of_patternParity_potential s injective h potential)
  have one := (eq_zero_or_one μ).resolve_left nonzero
  exact ⟨H, along, fun x => (shifts x).trans (congrArg (H x + ·) one)⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_square_potential
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_exchanged_square_coloring
