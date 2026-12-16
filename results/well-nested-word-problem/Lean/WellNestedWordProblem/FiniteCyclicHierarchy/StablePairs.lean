import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-! Stabilization of adjacent triangle sides along a branch. The sides of
triangle representatives are indexed by a single finite type. Markings at
successive levels identify the induced sets of sides with the same
`G × I`. A free action on edges gives uniqueness of the relative group
element whenever two sides lie on the same edge. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

variable {G I : Type}

/-- A pair of sides is stable at level `n` when their edges agree at
every level from `n` onward, in the common marking. -/
def StableAt (sameEdge : ℕ → (G × I) → (G × I) → Prop)
    (n : ℕ) (x y : G × I) : Prop :=
  ∀ k, n ≤ k → sameEdge k x y

theorem StableAt.mono {sameEdge : ℕ → (G × I) → (G × I) → Prop}
    {n m : ℕ} {x y : G × I} (stable : StableAt sameEdge n x y) (le : n ≤ m) :
    StableAt sameEdge m x y :=
  fun k mk => stable k (le.trans mk)

/-- At most one relative translation gives a pair of representative sides
that eventually stay on the same edge. The first occurrence times of these
finitely many pairs have a common bound. -/
theorem eventually_stableAt_iff [Group G] [Finite I]
    (sameEdge : ℕ → (G × I) → (G × I) → Prop)
    (equivariant : ∀ n (a g h : G) (i j : I),
      sameEdge n (a * g, i) (a * h, j) ↔ sameEdge n (g, i) (h, j))
    (free : ∀ n (i j : I) (g h : G),
      sameEdge n (1, i) (g, j) → sameEdge n (1, i) (h, j) → g = h) :
    ∃ N : ℕ, ∀ n m (x y : G × I), N ≤ n → n ≤ m →
      (StableAt sameEdge n x y ↔ StableAt sameEdge m x y) := by
  classical
  let _ := Fintype.ofFinite I
  let occurs (p : I × I) (n : ℕ) := ∃ g : G, StableAt sameEdge n (1, p.1) (g, p.2)
  let first (p : I × I) : ℕ :=
    if h : ∃ n, occurs p n then Nat.find h else 0
  let N : ℕ := Finset.univ.sup first
  refine ⟨N, fun n m ⟨a, i⟩ ⟨b, j⟩ after le => ⟨fun h => h.mono le, ?_⟩⟩
  intro stable
  let f : G := a⁻¹ * b
  have normalize (k : ℕ) : sameEdge k (1, i) (f, j) ↔ sameEdge k (a, i) (b, j) := by
    simpa only [inv_mul_cancel] using equivariant k a⁻¹ a b i j
  have later : StableAt sameEdge m (1, i) (f, j) :=
    fun k mk => (normalize k).mpr (stable k mk)
  have found : ∃ s, occurs (i, j) s := ⟨m, f, later⟩
  have firstSpec : occurs (i, j) (first (i, j)) := by
    simpa [first, found] using Nat.find_spec found
  obtain ⟨g, early⟩ := firstSpec
  have leN : first (i, j) ≤ N := Finset.le_sup (Finset.mem_univ (i, j))
  have earlyN := early.mono (leN.trans after)
  have same : g = f := free m i j g f (earlyN m le) (later m le_rfl)
  subst g
  exact fun k nk => (normalize k).mp (earlyN k nk)

end WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.eventually_stableAt_iff
