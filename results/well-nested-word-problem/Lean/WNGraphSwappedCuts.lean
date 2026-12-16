import WNGraphFiniteQuotientEnds
import WNGraphMinimumCut

/-! A free graph involution exchanging the two ends admits a finite
cut whose sides it exchanges exactly. A cut of least edge cardinality
under that symmetry has connected sides. -/
namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X : Type} {D : SimpleGraph X}

/-- Correct the colour on the finitely many orbits where the
involution did not exchange the sides. -/
theorem FiniteCut.exists_swapped_of_finiteDifference [D.LocallyFinite] {A : Set X} (cut : FiniteCut D A)
    (e : Equiv.Perm X) (square : ∀ x, e (e x) = x) (free : ∀ x, e x ≠ x)
    (selector : X → X) (constant : ∀ x, selector (e x) = selector x)
    (selected : ∀ x, selector x = x ∨ selector x = e x)
    (swap : FiniteDifference (e ⁻¹' A) Aᶜ) :
    ∃ U, FiniteCut D U ∧ e ⁻¹' U = Uᶜ ∧ FiniteDifference A U := by
  classical
  let bad : Set X := {x | e x ∈ A ↔ x ∈ A}
  have finite : bad.Finite := swap.subset (fun x hit opposite => by
    change e x ∈ A ↔ x ∈ A at hit
    change e x ∈ A ↔ x ∉ A at opposite
    tauto)
  have same (x : X) : e x ∈ bad ↔ x ∈ bad := by
    change (e (e x) ∈ A ↔ e x ∈ A) ↔ (e x ∈ A ↔ x ∈ A)
    rw [square x]
    exact iff_comm
  let U : Set X := {x | if x ∈ bad then selector x = x else x ∈ A}
  have diff : FiniteDifference A U := finite.subset (fun x hx => by
    by_contra out
    exact hx (by simp [U,out]))
  refine ⟨U,cut.congr_finiteDifference diff,?_,diff⟩
  ext x
  change e x ∈ U ↔ x ∉ U
  by_cases hit : x ∈ bad
  · have moved := (same x).mpr hit
    simp only [U,mem_ofPred_eq,ite_eq_left hit,ite_eq_left moved,constant]
    rcases selected x with own | other
    · simp [own,(free x).symm]
    · simp [other,free x]
  · have moved := mt (same x).mp hit
    change ¬ (e x ∈ A ↔ x ∈ A) at hit
    change (if e x ∈ bad then selector (e x) = e x else e x ∈ A) ↔
      ¬ (if x ∈ bad then selector x = x else x ∈ A)
    rw [ite_eq_right moved,ite_eq_right (show x ∉ bad from hit)]
    tauto

/-- Include both directions of each edge separating the two shores. -/
def crossingPairs (D : SimpleGraph X) (U : Set X) : Set (X × X) :=
  {p | D.Adj p.1 p.2 ∧ ¬ (p.1 ∈ U ↔ p.2 ∈ U)}

private theorem finite_crossingPairs {U : Set X} (cut : FiniteCut D U) :
    (crossingPairs D U).Finite := by
  apply (cut.finiteFrontier.prod cut.finiteFrontier).subset
  rintro ⟨x,y⟩ ⟨adj,diff⟩
  exact ⟨⟨y,adj,diff⟩,⟨x,adj.symm,fun h => diff h.symm⟩⟩

/-- A cut exchanged by an involution can be tightened on both sides
using only edges of the original cut. -/
theorem exists_swapped_connected_cut_within [D.LocallyFinite] (connected : D.Preconnected)
    (e : Equiv.Perm X) (square : ∀ x, e (e x) = x)
    (preserves : ∀ {x y : X}, D.Adj x y → D.Adj (e x) (e y))
    {A : Set X} (cutA : FiniteCut D A) (swapA : e ⁻¹' A = Aᶜ) :
    ∃ U, FiniteCut D U ∧ e ⁻¹' U = Uᶜ ∧ (D.induce U).Preconnected ∧ (D.induce Uᶜ).Preconnected ∧
      crossingPairs D U ⊆ crossingPairs D A := by
  classical
  have weights : ∃ n : ℕ, ∃ B, FiniteCut D B ∧ e ⁻¹' B = Bᶜ ∧
      crossingPairs D B ⊆ crossingPairs D A ∧ (crossingPairs D B).ncard = n :=
    ⟨_, A, cutA, swapA, subset_rfl, rfl⟩
  obtain ⟨U, cut, swap, within, count⟩ := Nat.find_spec weights
  have swapAt (x : X) : e x ∈ U ↔ x ∉ U := Set.ext_iff.mp swap x
  have joined : (D.induce U).Preconnected := by
    obtain ⟨line,N,_,inside⟩ := cut.exists_properLine_with_tails connected
    let b : U := ⟨line.atV N,inside N le_rfl⟩
    let C : Set X := {x | ∃ hx : x ∈ U, (D.induce U).Reachable b ⟨x,hx⟩}
    have tail (i : ℕ) : line.atV ((N+i : ℕ) : ℤ) ∈ C := by
      induction i with
      | zero => simpa only [Nat.add_zero] using (show b.val ∈ C from ⟨b.property,Reachable.refl _⟩)
      | succ i ih =>
        have index : ((N + (i + 1) : ℕ) : ℤ) = ((N+i : ℕ) : ℤ)+1 := by omega
        have member := inside (N+(i+1)) (Nat.le_add_right ..)
        rw [index] at member ⊢
        rcases line.step ((N+i : ℕ) : ℤ) with same | adj
        · exact same ▸ ih
        · exact ⟨member,ih.2.trans (Adj.reachable (G := D.induce U) adj)⟩
    have infC := line.infinite_of_positive_tail (S := C) (N := N) (fun i hi => by
      simpa only [Nat.add_sub_of_le hi] using tail (i-N))
    by_contra disconnected
    obtain ⟨r,miss⟩ : ∃ r : U, r.val ∉ C := by
      by_contra! all
      exact disconnected (fun x y => (all x).2.symm.trans (all y).2)
    let R : Set X := {x | ∃ hx : x ∈ U, (D.induce U).Reachable r ⟨x,hx⟩}
    let P := R ∪ e ⁻¹' R
    have contains : r.val ∈ P := Or.inl ⟨r.property,Reachable.refl _⟩
    have closed {x y : X} (adj : D.Adj x y) (hx : x ∈ R) (hy : y ∈ U) : y ∈ R :=
      ⟨hy,hx.2.trans (Adj.reachable (G := D.induce U) adj)⟩
    have P_of_in {x : X} (hx : x ∈ U) : x ∈ P ↔ x ∈ R :=
      ⟨fun hit => hit.resolve_right (fun h => (swapAt x).mp h.1 hx),Or.inl⟩
    have P_of_out {x : X} (hx : x ∉ U) : x ∈ P ↔ e x ∈ R :=
      ⟨fun hit => hit.resolve_left (fun h => hx h.1),Or.inr⟩
    have avoids {x : X} (hx : x ∈ C) : x ∉ P := by
      intro hit
      have hR := (P_of_in hx.1).mp hit
      exact miss ⟨r.property,hx.2.trans hR.2.symm⟩
    have memP (x : X) : e x ∈ P ↔ x ∈ P := by
      change (e x ∈ R ∨ e (e x) ∈ R) ↔ (x ∈ R ∨ e x ∈ R)
      rw [square x,or_comm]
    have stable {x y : X} (adj : D.Adj x y) (same : x ∈ U ↔ y ∈ U) : x ∈ P ↔ y ∈ P := by
      by_cases hx : x ∈ U
      · have hy := same.mp hx
        rw [P_of_in hx,P_of_in hy]
        exact ⟨fun h => closed adj h hy,fun h => closed adj.symm h hx⟩
      · have hy := mt same.mpr hx
        rw [P_of_out hx,P_of_out hy]
        exact ⟨fun h => closed (preserves adj) h ((swapAt y).mpr hy),
          fun h => closed (preserves adj.symm) h ((swapAt x).mpr hx)⟩
    let V : Set X := {x | if x ∈ P then x ∉ U else x ∈ U}
    have colour (x : X) : x ∈ V ↔ (x ∈ U ↔ x ∉ P) := by
      change (if x ∈ P then x ∉ U else x ∈ U) ↔ (x ∈ U ↔ x ∉ P)
      by_cases h : x ∈ P <;> simp [h]
    have swapV : e ⁻¹' V = Vᶜ := by
      ext x
      change e x ∈ V ↔ x ∉ V
      rw [colour,colour,swapAt,memP]
      tauto
    have includes : C ⊆ V := fun _ h => (colour _).mpr (iff_of_true h.1 (avoids h))
    have infV := infC.mono includes
    have new_subset : crossingPairs D V ⊆ crossingPairs D U := by
      rintro ⟨x,y⟩ ⟨adj,diff⟩
      refine ⟨adj,fun h => diff ?_⟩
      have same := stable adj h
      exact (colour x).trans ((iff_congr h (not_congr same)).trans (colour y).symm)
    have cutV : FiniteCut D V := by
      refine ⟨infV,fun finite => ?_,?_⟩
      · have other : e ⁻¹' Vᶜ = V := by rw [preimage_compl,swapV,compl_compl]
        exact infV (other ▸ finite.preimage e.injective.injOn)
      · apply cut.finiteFrontier.subset
        rintro x ⟨y,adj,diff⟩
        exact ⟨y,new_subset (show (x,y) ∈ crossingPairs D V from ⟨adj,diff⟩)⟩
    have bC : b.val ∈ C := ⟨b.property,Reachable.refl _⟩
    obtain ⟨path⟩ := connected r.val b.val
    obtain ⟨x,⟨y,adj,diff⟩,_,_⟩ := exists_crossing_prefix path (fun h => avoids bC (h.mp contains))
    have oldCross : ¬ (x ∈ U ↔ y ∈ U) := fun h => diff (stable adj h)
    have lost : (x,y) ∉ crossingPairs D V := by
      intro step
      apply step.2
      rw [colour,colour]
      tauto
    have strict : crossingPairs D V ⊂ crossingPairs D U :=
      ssubset_iff_subset_ne.mpr ⟨new_subset,fun eq => lost (eq.symm ▸ ⟨adj,oldCross⟩)⟩
    have min := Nat.find_min' weights ⟨V, cutV, swapV, new_subset.trans within, rfl⟩
    rw [← count] at min
    exact (Set.ncard_lt_ncard strict (finite_crossingPairs cut)).not_ge min
  let f : D.induce U →g D.induce Uᶜ :=
    { toFun := fun x => ⟨e x.val,fun h => (swapAt x.val).mp h x.property⟩
      map_rel' := fun adj => preserves adj }
  have onto : Function.Surjective f := by
    intro y
    exact ⟨⟨e y.val,(swapAt y.val).mpr y.property⟩,Subtype.ext (square y.val)⟩
  exact ⟨U, cut, swap, joined, joined.map f onto, within⟩

/-- An involution exchanging the sides of a finite cut also exchanges
the sides of some finite cut with both induced graphs connected. -/
theorem exists_swapped_connected_cut [D.LocallyFinite] (connected : D.Preconnected)
    (e : Equiv.Perm X) (square : ∀ x, e (e x) = x)
    (preserves : ∀ {x y : X}, D.Adj x y → D.Adj (e x) (e y))
    (someCut : ∃ A, FiniteCut D A ∧ e ⁻¹' A = Aᶜ) :
    ∃ U, FiniteCut D U ∧ e ⁻¹' U = Uᶜ ∧ (D.induce U).Preconnected ∧ (D.induce Uᶜ).Preconnected := by
  obtain ⟨A, cutA, swapA⟩ := someCut
  obtain ⟨U, cut, swap, inside, outside, _⟩ :=
    exists_swapped_connected_cut_within connected e square preserves cutA swapA
  exact ⟨U, cut, swap, inside, outside⟩

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.exists_swapped_of_finiteDifference
#print axioms WellNestedWordProblem.GraphEnds.exists_swapped_connected_cut_within
#print axioms WellNestedWordProblem.GraphEnds.exists_swapped_connected_cut
