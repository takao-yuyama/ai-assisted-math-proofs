import WellNestedWordProblem.AnnulusSplitting.SquareParity
import WellNestedWordProblem.AnnulusSplitting.PowerCoverComplexity
import WellNestedWordProblem.AnnulusSplitting.PowerDeckCuts

/-! In the square cover, the lifted markers of a one-sided pattern are
exactly the crossing edges of a finite cut exchanged by the odd deck map. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron WellNestedWordProblem.GraphEnds
open WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSquarePatternCut {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G P : Type} [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

local notation "D₂" => liftedGraph v (a ^ 2)
local notation "π₂" => powerGraphToCoset v a 2
local notation "down" => powerCellProjection v a 2

/-- A square-cover cut whose crossed cells are exactly the lifts of the
marked edges of the normal type. -/
structure SquarePatternCut (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P) where
  shore : Set (V × Geometry.Schreier.Vertex (a ^ 2))
  finiteCut : FiniteCut D₂ shore
  swaps : doubleDeckVertex a ⁻¹' shore = shoreᶜ
  support (c : CoverCell v (a ^ 2) 2) :
    c ∈ range (cutEdgeCell v (a ^ 2) shore) ↔ down c ∈ range s.edge

private theorem support_of_square_coloring (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (injective : Function.Injective s.edge) (H : V × Geometry.Schreier.Vertex (a ^ 2) → ZMod 2)
    (along : ∀ ⦃x y⦄, (D₂).Adj x y → patternParity s (π₂ x) (π₂ y) = H y - H x)
    (S : Set (V × Geometry.Schreier.Vertex (a ^ 2))) (color : S = {x | H x = 0})
    (c : CoverCell v (a ^ 2) 2) :
    c ∈ range (cutEdgeCell v (a ^ 2) S) ↔ down c ∈ range s.edge := by
  subst S
  let U : Set (V × Geometry.Schreier.Vertex (a ^ 2)) := {x | H x = 0}
  have projectVertex {d : CoverCell v (a ^ 2) 2} {x : V × Geometry.Schreier.Vertex (a ^ 2)} (hx : d.HasVertex x) :
      (down d).HasVertex (π₂ x) := ⟨hx.member, congrArg (powerCosetToCoset a 2) hx.sheet⟩
  constructor
  · rintro ⟨e, rfl⟩
    have ends := cutEdgeEnds v (a ^ 2) U e
    have zero : H e.val.1 = 0 := e.property.2.1
    have one : H e.val.2 = 1 := (eq_zero_or_one _).resolve_left e.property.2.2
    have marked := along e.property.1
    rw [zero, one, sub_zero] at marked
    have ne : (π₂ e.val.1).1 ≠ (π₂ e.val.2).1 := e.property.1.1.ne
    obtain ⟨p, left, right⟩ := (patternParity_eq_one_iff s injective ne).mp marked
    exact ⟨p, NormalType.edge_eq_of_two_endpoints left right (projectVertex ends.1) (projectVertex ends.2) ne⟩
  · rintro ⟨p, mark⟩
    obtain ⟨i, j, different, base⟩ := Finset.card_eq_two.mp c.base.property.2
    let hi : i ∈ c.base.val := by rw [base]; simp
    let hj : j ∈ c.base.val := by rw [base]; simp
    let x := liftedCellVertex v (a ^ 2) c ⟨i, hi⟩
    let y := liftedCellVertex v (a ^ 2) c ⟨j, hj⟩
    have cx : c.HasVertex x := ⟨hi, rfl⟩
    have cy : c.HasVertex y := ⟨hj, rfl⟩
    have edge : (D₂).Adj x y :=
      liftedCellVertex_adj v (a ^ 2) (f := c) (fun h => different (congrArg Subtype.val h))
    have marked : patternParity s (π₂ x) (π₂ y) = 1 :=
      (patternParity_eq_one_iff s injective (x := π₂ x) (y := π₂ y) different).mpr
      ⟨p, mark.symm ▸ projectVertex cx, mark.symm ▸ projectVertex cy⟩
    have unequal : H x ≠ H y := by
      intro equal
      have value := along edge
      rw [← equal, sub_self, marked] at value
      exact one_ne_zero value
    rcases eq_zero_or_one (H x) with zero | one
    · have outside : H y ≠ 0 := fun hy => unequal (zero.trans hy.symm)
      let e : CutEdge v (a ^ 2) U := ⟨(x, y), edge, zero, outside⟩
      have ends := cutEdgeEnds v (a ^ 2) U e
      exact ⟨e, NormalType.edge_eq_of_two_endpoints ends.1 ends.2 cx cy different⟩
    · have zero : H y = 0 := (eq_zero_or_one _).resolve_right (fun hy => unequal (one.trans hy.symm))
      have outside : H x ≠ 0 := one ▸ one_ne_zero
      let e : CutEdge v (a ^ 2) U := ⟨(y, x), edge.symm, zero, outside⟩
      have ends := cutEdgeEnds v (a ^ 2) U e
      exact ⟨e, NormalType.edge_eq_of_two_endpoints ends.1 ends.2 cy cx different.symm⟩

theorem finite_squareEdgeFiber (e : CoverCell v a 2) :
    Finite {d : CoverCell v (a ^ 2) 2 // down d = e} := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < e.base.val.card by rw [e.base.property.2]; decide)
  let _ : Finite {t : Geometry.Schreier.Vertex (a ^ 2) //
    Geometry.Schreier.quotientOfPower a (a ^ 2) 2 rfl t = e.sheet ⟨i, hi⟩} :=
    (Geometry.Schreier.finite_fiber_quotientOfPower (a := a) (n := 2) rfl (by decide)
      (e.sheet ⟨i, hi⟩)).to_subtype
  exact Finite.of_equiv _ (powerCellFiberEquiv v a 2 e ⟨i, hi⟩)

/-- A crossing edge upstairs consists of its unique projected marker and
one lifted cell over that marker. -/
def squareCutEdgeEquiv (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (injective : Function.Injective s.edge) (S : Set (V × Geometry.Schreier.Vertex (a ^ 2)))
    (support : ∀ c : CoverCell v (a ^ 2) 2,
      c ∈ range (cutEdgeCell v (a ^ 2) S) ↔ down c ∈ range s.edge) :
    CutEdge v (a ^ 2) S ≃ Σ p : P, {d : CoverCell v (a ^ 2) 2 // down d = s.edge p} := by
  let Over := {d : CoverCell v (a ^ 2) 2 // down d ∈ range s.edge}
  let fromCut (e : CutEdge v (a ^ 2) S) : Over := ⟨cutEdgeCell v (a ^ 2) S e, (support _).mp ⟨e, rfl⟩⟩
  let mark (t : Σ p : P, {d : CoverCell v (a ^ 2) 2 // down d = s.edge p}) : Over :=
    ⟨t.2.val, t.1, t.2.property.symm⟩
  refine (Equiv.ofBijective fromCut ⟨?_, ?_⟩).trans (Equiv.ofBijective mark ⟨?_, ?_⟩).symm
  · intro e f same
    exact cutEdgeCell_injective S (congrArg Subtype.val same)
  · rintro ⟨d, contains⟩
    obtain ⟨e, same⟩ := (support d).mpr contains
    exact ⟨e, Subtype.ext same⟩
  · rintro ⟨p, e⟩ ⟨q, f⟩ same
    have cell : e.val = f.val := congrArg Subtype.val same
    have marker := injective (e.property.symm.trans ((congrArg down cell).trans f.property))
    subst q
    exact congrArg (Sigma.mk p) (Subtype.ext cell)
  · rintro ⟨d, p, hit⟩
    exact ⟨⟨p, d, hit.symm⟩, rfl⟩

theorem SquarePatternCut.weight [Finite P]
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P} (C : SquarePatternCut s)
    (injective : Function.Injective s.edge) (live : Function.Injective (fun j : ℤ => a ^ j)) :
    (crossingEdges D₂ C.shore).ncard = 2 * Nat.card P := by
  classical
  let _ := Fintype.ofFinite P
  let _ (p : P) := finite_squareEdgeFiber (s.edge p)
  change Nat.card (CutEdge v (a ^ 2) C.shore) = _
  rw [Nat.card_congr (squareCutEdgeEquiv s injective C.shore C.support), Nat.card_sigma]
  have two (p : P) := natCard_powerCellFiber v a 2 (by decide : 0 < 2) (s.edge p) (by decide) live
  simp [two, Nat.card_eq_fintype_card, mul_comm]

variable [Fintype V]

/-- The color-zero vertices in the square cover give an essential finite cut
whenever the square cover has infinitely many vertices. -/
theorem nonempty_squarePatternCut_of_noncoorientable [SimplyConnectedSpace (CosetCover v (1 : G))]
    [Infinite (V × Geometry.Schreier.Vertex (a ^ 2))] [Finite P]
    (connected : (liftedGraph v (1 : G)).Preconnected) (base : V × Geometry.Schreier.Vertex (1 : G))
    (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (bad : s.Noncoorientable) (injective : Function.Injective s.edge) :
    Nonempty (SquarePatternCut s) := by
  obtain ⟨H, along, moves⟩ := exists_exchanged_square_coloring connected base s bad injective
  let S : Set (V × Geometry.Schreier.Vertex (a ^ 2)) := {x | H x = 0}
  let deck := powerDeckVertex (V := V) a 2
  have swaps : deck ⁻¹' S = Sᶜ := by
    ext x
    change H (doubleDeckVertex a x) = 0 ↔ H x ≠ 0
    rw [moves]
    rcases eq_zero_or_one (H x) with zero | one
    · simp [zero]
    · rw [one]
      decide
  have exchange : deck '' S = Sᶜ := by
    ext y
    obtain ⟨x, rfl⟩ := deck.surjective y
    rw [deck.injective.mem_set_image, mem_compl_iff, ← mem_preimage, swaps, mem_compl_iff, not_not]
  have left : S.Infinite := by
    intro finite
    have other : Sᶜ.Finite := exchange ▸ finite.image deck
    exact Set.infinite_univ (by simpa only [union_compl_self] using finite.union other)
  have right : Sᶜ.Infinite := exchange ▸ left.image deck.injective.injOn
  have support := support_of_square_coloring s injective H along S rfl
  let _ (p : P) := finite_squareEdgeFiber (s.edge p)
  let _ : Finite (CutEdge v (a ^ 2) S) := Finite.of_equiv _ (squareCutEdgeEquiv s injective S support).symm
  have finite : (range (fun e : CutEdge v (a ^ 2) S => e.val)).Finite := finite_range _
  have frontierFinite : (frontier D₂ S).Finite := by
    apply ((finite.image Prod.fst).union (finite.image Prod.snd)).subset
    rintro x ⟨y, edge, crosses⟩
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun hy => crosses (iff_of_true hx hy)
      let e : CutEdge v (a ^ 2) S := ⟨(x, y), edge, hx, hy⟩
      exact Or.inl ⟨e.val, ⟨e, rfl⟩, rfl⟩
    · have hy : y ∈ S := by_contra fun hy => crosses (iff_of_false hx hy)
      let e : CutEdge v (a ^ 2) S := ⟨(y, x), edge.symm, hy, hx⟩
      exact Or.inr ⟨e.val, ⟨e, rfl⟩, rfl⟩
  exact ⟨⟨S, ⟨left, right, frontierFinite⟩, swaps, support⟩⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.SquarePatternCut.weight
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.nonempty_squarePatternCut_of_noncoorientable
