import WellNestedWordProblem.AnnulusSplitting.NormalTriangles
import WNGraphCutRays

/-! A finite cut of minimum edge cardinality in a connected graph has
connected induced graphs on both sides. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {V : Type} {D : SimpleGraph V}

theorem ProperLine.infinite_of_negative_tail (line : ProperLine D) {S : Set V} {N : ℕ}
    (tail : ∀ l : ℕ, N ≤ l → line.atV (.negSucc l) ∈ S) : S.Infinite := by
  classical
  intro finite
  obtain ⟨M,escape⟩ := line.escape finite.toFinset
  have large : M ≤ (Int.negSucc (max N M)).natAbs := by
    change M ≤ max N M + 1
    exact (le_max_right _ _).trans (Nat.le_succ _)
  exact escape _ large (finite.mem_toFinset.mpr (tail _ (le_max_left _ _)))

theorem ProperLine.infinite_of_positive_tail (line : ProperLine D) {S : Set V} {N : ℕ}
    (tail : ∀ r : ℕ, N ≤ r → line.atV r ∈ S) : S.Infinite := by
  classical
  intro finite
  obtain ⟨M,escape⟩ := line.escape finite.toFinset
  have large : M ≤ (Int.ofNat (max N M)).natAbs := le_max_right _ _
  exact escape _ large (finite.mem_toFinset.mpr (tail _ (le_max_left _ _)))

private theorem complement_cut {S : Set V} (cut : FiniteCut D S) : FiniteCut D Sᶜ := by
  refine ⟨cut.rightInfinite,by simpa only [compl_compl] using cut.leftInfinite,?_⟩
  have frontier_eq : frontier D Sᶜ = frontier D S := by
    ext x
    simp only [frontier,mem_ofPred_eq,mem_compl_iff,not_iff_not]
  rw [frontier_eq]
  exact cut.finiteFrontier

private def crossingEdgesComplEquiv (D : SimpleGraph V) (S : Set V) :
    crossingEdges D Sᶜ ≃ crossingEdges D S where
  toFun p := ⟨p.val.swap,p.property.1.symm,by
    simpa only [Prod.fst_swap,mem_compl_iff,not_not] using p.property.2.2,
      p.property.2.1⟩
  invFun p := ⟨p.val.swap,p.property.1.symm,p.property.2.2,fun outside => outside p.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem FiniteCut.complement {S : Set V} (cut : FiniteCut D S) : FiniteCut D Sᶜ :=
  complement_cut cut

/-- Reversing the directed edge identifies the boundaries of complementary cuts. -/
def complementCrossingEquiv (D : SimpleGraph V) (S : Set V) :
    crossingEdges D Sᶜ ≃ crossingEdges D S :=
  crossingEdgesComplEquiv D S

@[simp] theorem complementCrossingEquiv_val (D : SimpleGraph V) (S : Set V)
    (e : crossingEdges D Sᶜ) : (complementCrossingEquiv D S e).val = e.val.swap := rfl

private theorem preconnected_side_of_minimum [D.LocallyFinite] (connected : D.Preconnected)
    {S : Set V} (cut : FiniteCut D S)
    (minimum : ∀ T : Set V, FiniteCut D T → (crossingEdges D S).ncard ≤ (crossingEdges D T).ncard) :
    (D.induce S).Preconnected := by
  classical
  obtain ⟨line,N,outside,inside⟩ := cut.exists_properLine_with_tails connected
  let b : S := ⟨line.atV N,inside N le_rfl⟩
  let C : Set V := {x | ∃ hx : x ∈ S, (D.induce S).Reachable b ⟨x,hx⟩}
  have subset : C ⊆ S := fun _ hx => hx.1
  have closed {x y : V} (edge : D.Adj x y) (hx : x ∈ C) (hy : y ∈ S) : y ∈ C :=
    ⟨hy,hx.2.trans (Adj.reachable (G := D.induce S) edge)⟩
  have tail (i : ℕ) : line.atV ((N + i : ℕ) : ℤ) ∈ C := by
    induction i with
    | zero =>
      simpa only [Nat.add_zero] using (show b.val ∈ C from ⟨b.property,Reachable.refl _⟩)
    | succ i ih =>
      have next : ((N + (i + 1) : ℕ) : ℤ) = ((N + i : ℕ) : ℤ) + 1 := by omega
      have inS := inside (N + (i + 1)) (Nat.le_add_right _ _)
      rw [next] at inS ⊢
      rcases line.step ((N + i : ℕ) : ℤ) with same | adj
      · exact same ▸ ih
      · exact closed adj ih inS
  have C_infinite : C.Infinite := line.infinite_of_positive_tail (N := N) (fun i hi => by
    simpa only [Nat.add_sub_of_le hi] using tail (i - N))
  have C_crossing {x y : V} (adj : D.Adj x y) (h : ¬ (x ∈ C ↔ y ∈ C)) :
      ¬ (x ∈ S ↔ y ∈ S) := fun same => h
    ⟨fun hx => closed adj hx (same.mp (subset hx)),
      fun hy => closed adj.symm hy (same.mpr (subset hy))⟩
  have C_cut : FiniteCut D C := by
    refine ⟨C_infinite,cut.rightInfinite.mono (compl_subset_compl.mpr subset),?_⟩
    apply cut.finiteFrontier.subset
    rintro x ⟨y,adj,cross⟩
    exact ⟨y,adj,C_crossing adj cross⟩
  have crossing_inclusion : crossingEdges D C ⊆ crossingEdges D S := by
    rintro ⟨x,y⟩ ⟨adj,hx,hy⟩
    exact ⟨adj,subset hx,fun h => hy (closed adj hx h)⟩
  have all : S ⊆ C := by
    intro z hz
    by_contra! missing
    let A : Set V := {x | x ∈ S ∧ x ∉ C}
    obtain ⟨path⟩ := connected z (line.atV (.negSucc 0))
    have start : z ∈ A := ⟨hz,missing⟩
    have stop : line.atV (.negSucc 0) ∉ A := fun h => outside 0 h.1
    obtain ⟨⟨⟨x,y⟩,adj⟩,_,hx,hy⟩ := path.exists_boundary_dart A start stop
    have outS : y ∉ S := fun ys => hy ⟨ys,fun yc => hx.2 (closed adj.symm yc hx.1)⟩
    have strict : crossingEdges D C ⊂ crossingEdges D S := by
      refine ssubset_iff_subset_ne.mpr ⟨crossing_inclusion,fun eq => ?_⟩
      have crossing : (x,y) ∈ crossingEdges D S := ⟨adj,hx.1,outS⟩
      have lost : (x,y) ∈ crossingEdges D C := eq.symm ▸ crossing
      exact hx.2 lost.2.1
    exact (Set.ncard_lt_ncard strict cut.finite_crossingEdges).not_ge (minimum C C_cut)
  intro x y
  exact (all x.property).2.symm.trans (all y.property).2

/-- Both induced graphs of a least-cardinality finite crossing cut are
connected. -/
theorem FiniteCut.preconnected_sides_of_minimum [D.LocallyFinite] (connected : D.Preconnected)
    {S : Set V} (cut : FiniteCut D S)
    (minimum : ∀ T : Set V, FiniteCut D T → (crossingEdges D S).ncard ≤ (crossingEdges D T).ncard) :
    (D.induce S).Preconnected ∧ (D.induce Sᶜ).Preconnected := by
  refine ⟨preconnected_side_of_minimum connected cut minimum,
    preconnected_side_of_minimum connected (complement_cut cut) ?_⟩
  intro T cut_T
  calc
    (crossingEdges D Sᶜ).ncard = (crossingEdges D S).ncard :=
      Nat.card_congr (crossingEdgesComplEquiv D S)
    _ ≤ (crossingEdges D Tᶜ).ncard := minimum Tᶜ (complement_cut cut_T)
    _ = (crossingEdges D T).ncard := Nat.card_congr (crossingEdgesComplEquiv D T)

end WellNestedWordProblem.GraphEnds
