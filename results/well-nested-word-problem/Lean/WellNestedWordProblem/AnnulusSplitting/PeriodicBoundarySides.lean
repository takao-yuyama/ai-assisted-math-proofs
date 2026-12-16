import WNGeometryInvariantSides

/-! The union of the negative sides of a periodic family separates
the complement of its two accumulation points. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open Set Filter Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]

private theorem isClosed_union_of_converging_closed_sets {p : X} (K : ℕ → Set X)
    (closed : ∀ n, IsClosed (K n))
    (tails : ∀ U : Set X, IsOpen U → p ∈ U → ∃ N : ℕ, ∀ n ≥ N, K n ⊆ U) :
    IsClosed (insert p (⋃ n, K n)) := by
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have different : x ≠ p := fun eq => hx (Or.inl eq)
  obtain ⟨U, V, openU, openV, inU, inV, apart⟩ := t2_separation different
  obtain ⟨N, after⟩ := tails V openV inV
  let F := ⋃ n ∈ (Finset.range N : Set ℕ), K n
  have finiteClosed : IsClosed F := isClosed_biUnion_finset (fun n _ => closed n)
  have offF : x ∉ F := by
    intro hit
    obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hit
    exact hx (Or.inr (mem_iUnion.mpr ⟨n, hn⟩))
  refine mem_of_superset (inter_mem (openU.mem_nhds inU) (finiteClosed.isOpen_compl.mem_nhds offF)) ?_
  intro y hy hit
  rcases hit with eq | rest
  · exact Set.disjoint_left.mp apart hy.1 (eq.symm ▸ inV)
  · obtain ⟨n, hn⟩ := mem_iUnion.mp rest
    by_cases less : n < N
    · exact hy.2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr less, hn⟩)
    · exact Set.disjoint_left.mp apart hy.1 (after n (Nat.le_of_not_gt less) hn)

/-- The negative sides accumulate at the two fixed poles in their
respective directions. When nonadjacent negative sides are disjoint,
their union omits a point off the two poles because the original
positive side is preconnected. -/
theorem boundarySides_of_negativeSideOrbit {p q : X} {A : Set X} {L : ℤ → Set X}
    (ne : p ≠ q) (connected : IsPreconnected A) (pos : p ∈ A) (neg : q ∈ A)
    (outside : ∀ i, p ∉ L i ∧ q ∉ L i) (closed : ∀ i, IsClosed (L i))
    (apart : ∀ i j : ℤ, i + 1 < j → Disjoint (L i) (L j))
    (later : ∀ U : Set X, IsOpen U → p ∈ U → ∃ N : ℕ, ∀ n ≥ N, L (n : ℤ) ⊆ U)
    (earlier : ∀ U : Set X, IsOpen U → q ∈ U → ∃ N : ℕ, ∀ n ≥ N, L (-(n : ℤ)) ⊆ U)
    (seam : ∀ x ∈ A, x ∈ L 0 → x ∈ L (-1) ∨ x ∈ L 1)
    (inner : ∀ (i : ℤ) x, x ∈ L i → ∃ j : ℤ, x ∈ interior (L j))
    (nonempty : (L 0).Nonempty) :
    ∃ S : BoundarySides p q, S.left = ⋃ i, L i := by
  classical
  let forward := insert p (⋃ n : ℕ, L ((n : ℤ) + 1))
  let backward := insert q (⋃ n : ℕ, L (-((n : ℤ) + 1)))
  let U := ⋃ i, L i
  let V := (forward ∪ backward ∪ L 0)ᶜ
  have closedForward : IsClosed forward := by
    apply isClosed_union_of_converging_closed_sets _ (fun n => closed _)
    intro W wo wp
    obtain ⟨N, h⟩ := later W wo wp
    exact ⟨N, fun n hn => by simpa only [Nat.cast_add, Nat.cast_one] using h (n + 1) (by omega)⟩
  have closedBackward : IsClosed backward := by
    apply isClosed_union_of_converging_closed_sets _ (fun n => closed _)
    intro W wo wq
    obtain ⟨N, h⟩ := earlier W wo wq
    exact ⟨N, fun n hn => by simpa only [Nat.cast_add, Nat.cast_one] using h (n + 1) (by omega)⟩
  have disjoint : Disjoint forward backward := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with rfl | hx
    · rcases hy with eq | hy
      · exact ne eq
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        exact (outside _).1 hj
    · rcases hy with rfl | hy
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact (outside _).2 hi
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        exact Set.disjoint_left.mp (apart (-((j : ℤ) + 1)) ((i : ℤ) + 1) (by omega)) hj hi
  have union (x : X) : x ∈ forward ∪ backward ∪ L 0 ↔ x = p ∨ x = q ∨ x ∈ U := by
    constructor
    · rintro (((rfl | hp) | (rfl | hq)) | hzero)
      · exact Or.inl rfl
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨_, hi⟩))
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨_, hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨0, hzero⟩))
    · rintro (rfl | rfl | hu)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
        rcases lt_trichotomy i 0 with negative | rfl | positive
        · have eq : -(((-i - 1).toNat : ℤ) + 1) = i := by omega
          exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨(-i - 1).toNat, eq.symm ▸ hi⟩)))
        · exact Or.inr hi
        · have eq : ((i - 1).toNat : ℤ) + 1 = i := by omega
          exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(i - 1).toNat, eq.symm ▸ hi⟩)))
  have openU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := inner i x hi
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp hj) (subset_iUnion L j)
  have full : U ∪ V = ({p, q} : Set X)ᶜ := by
    ext x
    have neither : x ∈ U → x ≠ p ∧ x ≠ q := by
      intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨fun eq => (outside i).1 (eq ▸ hi), fun eq => (outside i).2 (eq ▸ hi)⟩
    change (x ∈ U ∨ x ∉ forward ∪ backward ∪ L 0) ↔ x ∉ ({p, q} : Set X)
    rw [union x]
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · exact fun h => h.elim neither (fun h => ⟨h.1, h.2.1⟩)
    · intro h
      by_cases hx : x ∈ U
      · exact Or.inl hx
      · exact Or.inr ⟨h.1, h.2, hx⟩
  have rightNonempty : V.Nonempty := by
    by_contra empty
    have cover : A ⊆ forward ∪ backward := by
      intro x hx
      have all : x ∈ forward ∪ backward ∪ L 0 := by
        by_contra h
        exact empty ⟨x, h⟩
      rcases all with inEither | onSeam
      · exact inEither
      · exact (seam x hx onSeam).elim
          (fun h => Or.inr (Or.inr (mem_iUnion.mpr ⟨0, h⟩)))
          (fun h => Or.inl (Or.inr (mem_iUnion.mpr ⟨0, h⟩)))
    have none : A ∩ (forward ∩ backward) = ∅ := by rw [Set.disjoint_iff_inter_eq_empty.mp disjoint]; simp
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp connected forward backward
      closedForward closedBackward cover none with left | right
    · exact Set.disjoint_left.mp disjoint (left neg) (Or.inl rfl)
    · exact Set.disjoint_left.mp disjoint (Or.inl rfl) (right pos)
  refine ⟨⟨U, V, openU, ((closedForward.union closedBackward).union (closed 0)).isOpen_compl,
    ?_, full, nonempty.mono (subset_iUnion L 0), rightNonempty⟩, rfl⟩
  exact Set.disjoint_left.mpr (fun _ h outsideUnion => outsideUnion ((union _).mpr (Or.inr (Or.inr h))))

end WellNestedWordProblem.Geometry.RayBoundary

#print axioms WellNestedWordProblem.Geometry.RayBoundary.boundarySides_of_negativeSideOrbit
