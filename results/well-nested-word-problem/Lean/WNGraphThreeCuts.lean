import WNGraphCutCocycleDescent
import WNGraphManyEnds
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Three pairwise disjoint infinite sides with finite frontier give
three relative ends. In a finite-fiber graph cover, such sides arise
when a connected infinite side admits two colours upstairs that are
preserved along all its lifted edges. -/
namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X Y : Type} {D : SimpleGraph X} {E : SimpleGraph Y}

theorem exists_three_ends_of_disjoint_finiteCuts [D.LocallyFinite] (connected : D.Preconnected)
    (parts : Fin 3 → Set X) (disjoint : Pairwise fun i j => Disjoint (parts i) (parts j))
    (cuts : ∀ i, FiniteCut D (parts i)) :
    ∃ e : Fin 3 → D.end, Function.Injective e := by
  classical
  let obstacle i := (cuts i).finiteFrontier.toFinset
  let B := Finset.univ.biUnion obstacle
  have const (i : Fin 3) (x : X) (hx : x ∉ B) (y : X) (_ : y ∉ B) (adj : D.Adj x y) :
      x ∈ parts i ↔ y ∈ parts i := by
    by_contra cross
    exact hx (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(cuts i).finiteFrontier.mem_toFinset.mpr
      (FiniteCut.crossing_mem adj cross)⟩)
  choose C large subset using
    fun i => exists_infinite_component_in connected B (parts i) (cuts i).leftInfinite (const i)
  apply (end_family_iff_infinite_complement_components connected 3).mpr
  refine ⟨B,C,fun i j same => ?_,large⟩
  by_contra ne
  obtain ⟨x,hx⟩ := (large i).nonempty
  exact Set.disjoint_left.mp (disjoint ne) (subset i hx) (subset j (same ▸ hx))

/-- A finite cut in a graph cover cannot take both colours above one
connected side unless the cover admits three disjoint infinite cuts. -/
theorem exists_three_disjoint_finiteCuts_of_split_lift
    (π : D →g E) (onto : Function.Surjective π)
    (edgeLift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    {S : Set Y} {U : Set X} (cut : FiniteCut E S) (inside : (E.induce S).Preconnected)
    (finite : (π ⁻¹' frontier E S).Finite)
    (constant : ∀ {x y}, D.Adj x y → π x ∈ S → π y ∈ S → (x ∈ U ↔ y ∈ U))
    (hit : (π ⁻¹' S ∩ U).Nonempty) (miss : (π ⁻¹' S ∩ Uᶜ).Nonempty) :
    ∃ parts : Fin 3 → Set X, (Pairwise fun i j => Disjoint (parts i) (parts j)) ∧
      ∀ i, FiniteCut D (parts i) := by
  let A := π ⁻¹' S ∩ U
  let B := π ⁻¹' S ∩ Uᶜ
  let C := π ⁻¹' Sᶜ
  obtain ⟨a,ha⟩ := hit
  obtain ⟨b,hb⟩ := miss
  have coveredA : Set.SurjOn π A S := surjOn_of_lift_closed_on_side π edgeLift ha ha.1 inside
    (fun adj hx hy => ⟨hy,(constant adj hx.1 hy).mp hx.2⟩)
  have coveredB : Set.SurjOn π B S := surjOn_of_lift_closed_on_side π edgeLift hb hb.1 inside
    (fun adj hx hy => ⟨hy,mt (constant adj hx.1 hy).mpr hx.2⟩)
  have coveredC : Set.SurjOn π C Sᶜ := by
    intro y hy
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,show π x ∈ Sᶜ from hx.symm ▸ hy,hx⟩
  have infA : A.Infinite := fun h => cut.leftInfinite (h.of_surjOn _ coveredA)
  have infB : B.Infinite := fun h => cut.leftInfinite (h.of_surjOn _ coveredB)
  have infC : C.Infinite := fun h => cut.rightInfinite (h.of_surjOn _ coveredC)
  have AB : Disjoint A B := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have AC : Disjoint A C := Set.disjoint_left.mpr (fun _ hx hy => hy hx.1)
  have BC : Disjoint B C := Set.disjoint_left.mpr (fun _ hx hy => hy hx.1)
  have edge {x y : X} (adj : D.Adj x y) (same : π x ∈ S ↔ π y ∈ S) :
      (x ∈ A ↔ y ∈ A) ∧ (x ∈ B ↔ y ∈ B) ∧ (x ∈ C ↔ y ∈ C) := by
    by_cases hx : π x ∈ S
    · have hy := same.mp hx
      have agree := constant adj hx hy
      exact ⟨⟨fun h => ⟨hy,agree.mp h.2⟩,fun h => ⟨hx,agree.mpr h.2⟩⟩,
        ⟨fun h => ⟨hy,mt agree.mpr h.2⟩,fun h => ⟨hx,mt agree.mp h.2⟩⟩,not_congr same⟩
    · have hy := mt same.mpr hx
      exact ⟨iff_of_false (fun h => hx h.1) (fun h => hy h.1),
        iff_of_false (fun h => hx h.1) (fun h => hy h.1),not_congr same⟩
  have pack {P Q : Set X} (infP : P.Infinite) (infQ : Q.Infinite) (apart : Disjoint P Q)
      (agree : ∀ {x y}, D.Adj x y → (π x ∈ S ↔ π y ∈ S) → (x ∈ P ↔ y ∈ P)) :
      FiniteCut D P := by
    refine ⟨infP,infQ.mono (fun _ h hp => Set.disjoint_left.mp apart hp h),finite.subset ?_⟩
    rintro x ⟨y,adj,cross⟩
    exact FiniteCut.crossing_mem (π.map_adj adj) (fun same => cross (agree adj same))
  refine ⟨![A,B,C],?_,?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    all_goals first | exact (ne rfl).elim | exact AB | exact AB.symm | exact AC | exact AC.symm | exact BC | exact BC.symm
  · intro i
    fin_cases i
    · exact pack infA infC AC (fun adj same => (edge adj same).1)
    · exact pack infB infC BC (fun adj same => (edge adj same).2.1)
    · exact pack infC infA AC.symm (fun adj same => (edge adj same).2.2)

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.exists_three_ends_of_disjoint_finiteCuts
#print axioms WellNestedWordProblem.GraphEnds.exists_three_disjoint_finiteCuts_of_split_lift
