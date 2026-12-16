import WNGeometryCutRelationMaximal

/-! A successor of finite-cut separation counts the distinct classes
of separators for the current convex relation. It does not merge any
two points with a rationally ordered family of separating cuts. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X : Type} [TopologicalSpace X]

/-- Coarsening by a finite number of classes of separating cut points. -/
def finiteCutSuccessor (R : Setoid X) : Setoid X where
  r x y := (Quotient.mk R '' singletonSeparators x y).Finite
  iseqv := by
    constructor
    · intro x
      exact ((finiteCutSetoid X).refl x : (singletonSeparators x x).Finite).image _
    · intro x y h
      rwa [singletonSeparators_comm y x]
    · intro x y z hx hy
      apply ((hx.union hy).insert (Quotient.mk R y)).subset
      rintro _ ⟨p, sep, rfl⟩
      rcases singletonSeparators_triangle x y z sep with eq | l | r
      · exact Or.inl (congrArg (Quotient.mk R) eq)
      · exact Or.inr (Or.inl (mem_image_of_mem _ l))
      · exact Or.inr (Or.inr (mem_image_of_mem _ r))

theorem le_finiteCutSuccessor (R : Setoid X) (convex : CutConvex R) : R ≤ finiteCutSuccessor R := by
  intro x y same
  refine (finite_singleton (Quotient.mk R x)).subset ?_
  rintro _ ⟨p, sep, rfl⟩
  exact Quotient.sound (R.symm (convex same sep))

theorem finiteCutSuccessor_equivariant (R : Setoid X) (f : X ≃ₜ X)
    (equiv : ∀ {x y : X}, R.r x y → R.r (f x) (f y)) {x y : X}
    (h : (finiteCutSuccessor R).r x y) : (finiteCutSuccessor R).r (f x) (f y) := by
  let F := Quotient.map f (fun _ _ => equiv)
  change (Quotient.mk R '' singletonSeparators (f x) (f y)).Finite
  rw [← singletonSeparators_map, image_image]
  exact (show (Quotient.mk R '' singletonSeparators x y).Finite from h).image F
    |>.subset (by rw [image_image]; exact Subset.rfl)

variable [ConnectedSpace X]

theorem finiteCutSuccessor_convex (R : Setoid X) : CutConvex (finiteCutSuccessor R) := by
  intro x y z h mid
  exact h.subset (image_mono (separators_of_subinterval mid))

private theorem rational_cut_increasing {x y : X} (a : RationalCuts x y) {i j : ℚ} (lt : i < j) :
    a.point i ∈ (a.side j).rightᶜ ∧ a.point j ∈ (a.side i).leftᶜ := by
  have inI : a.point i ∈ (a.side i).left ∩ (a.side i).right := (a.side i).seam ▸ mem_singleton _
  have inJ : a.point j ∈ (a.side j).left ∩ (a.side j).right := (a.side j).seam ▸ mem_singleton _
  have neq := a.injective.ne lt.ne
  have left : (a.side i).left ⊆ (a.side j).left := by
    rw [← (a.side i).closure_side, ← (a.side j).closure_side]
    exact closure_mono (a.nested lt).le
  refine ⟨fun inR => neq ?_, fun inL => neq ?_⟩
  · exact show a.point i ∈ ({a.point j} : Set X) from (a.side j).seam ▸
      (show a.point i ∈ (a.side j).left ∩ (a.side j).right from ⟨left inI.1, inR⟩)
  · have r : a.point j ∈ (a.side i).right := by
      by_contra out
      exact (a.nested lt).le out inJ.2
    exact (show a.point j ∈ ({a.point i} : Set X) from (a.side i).seam ▸
      (show a.point j ∈ (a.side i).left ∩ (a.side i).right from ⟨inL, r⟩)).symm

private theorem rational_cuts_between_indices {x y : X} (a : RationalCuts x y) {i j : ℚ}
    (lt : i < j) : Nonempty (RationalCuts (a.point i) (a.point j)) := by
  let _ : Nonempty (Ioo i j) := by
    obtain ⟨q, iq, qj⟩ := exists_between lt
    exact ⟨⟨q, iq, qj⟩⟩
  let emb : ℚ ↪o Ioo i j := (Order.embedding_from_countable_to_dense ℚ (Ioo i j)).some
  let ins := emb.trans (OrderEmbedding.subtype (· ∈ Ioo i j))
  exact ⟨a.restrictTo ins (a.point i) (a.point j)
    (fun t => (rational_cut_increasing a (emb t).property.1).1)
    (fun t => (rational_cut_increasing a (emb t).property.2).2)⟩

theorem finiteCutSuccessor_le_rational (R : Setoid X) (below : R ≤ rationalCutSetoid X) :
    finiteCutSuccessor R ≤ rationalCutSetoid X := by
  intro x y h
  refine ⟨fun a => ?_⟩
  have distinct {i j : ℚ} (lt : i < j) (eq : Quotient.mk R (a.point i) = Quotient.mk R (a.point j)) :
      False := by
    obtain ⟨cuts⟩ := rational_cuts_between_indices a lt
    exact (below (Quotient.exact eq)).false cuts
  have inj : Function.Injective (fun i : ℚ => Quotient.mk R (a.point i)) := by
    intro i j eq
    rcases lt_trichotomy i j with less | equal | more
    · exact (distinct less eq).elim
    · exact equal
    · exact (distinct more eq.symm).elim
  exact Set.infinite_range_of_injective inj (h.subset (by
    rintro z ⟨i, rfl⟩
    exact mem_image_of_mem _ ⟨a.side i, a.left i, a.right i⟩))

#print axioms le_finiteCutSuccessor
#print axioms finiteCutSuccessor_equivariant
#print axioms finiteCutSuccessor_convex
#print axioms finiteCutSuccessor_le_rational
end WellNestedWordProblem.Geometry.RayBoundary
