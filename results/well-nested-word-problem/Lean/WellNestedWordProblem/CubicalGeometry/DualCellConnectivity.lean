import WNGeometryDualCubes

/-! The actual dual cells contain all intermediate Boolean flips.
An edgewise constant value is therefore constant throughout a cell. -/

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

theorem adjacent_insert_flip (o x y : Orientation seeds) (S : Finset (Set G)) (U : Set G)
    (uChosen : U ∈ o.chosen) (uFresh : U ∉ S)
    (px : ∀ V,V ∈ x.chosen ↔ flipChoice o S V)
    (py : ∀ V,V ∈ y.chosen ↔ flipChoice o (insert U S) V) :
    (dualGraph seeds).Adj x y := by
  classical
  have old : U ∈ x.chosen := (px U).mpr (.inl ⟨uChosen,uFresh⟩)
  have new : Uᶜ ∈ y.chosen := (py Uᶜ).mpr (.inr (by simp))
  have uWall := o.contained uChosen
  have oldOpp : Uᶜ ∉ x.chosen := fun h => ((x.opposite U uWall).mp h) old
  have newOpp : U ∉ y.chosen := (y.opposite U uWall).mp new
  have unchanged (V : Set G) (different : V ≠ U) (other : Vᶜ ≠ U) :
      V ∈ x.chosen ↔ V ∈ y.chosen := by
    rw [px,py]
    simp only [flipChoice,Finset.mem_insert,different,other,false_or]
  refine ⟨U,?_ ,?_⟩
  · ext V
    change (V ∈ x.chosen ∧ V ∉ y.chosen) ↔ V ∈ ({U} : Set (Set G))
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨inside,outside⟩
      by_contra different
      by_cases other : Vᶜ = U
      · have eq : V = Uᶜ := by simpa only [compl_compl] using congrArg Compl.compl other
        exact oldOpp (eq ▸ inside)
      · exact outside ((unchanged V different other).mp inside)
    · rintro rfl
      exact ⟨old,newOpp⟩
  · ext V
    change (V ∈ y.chosen ∧ V ∉ x.chosen) ↔ V ∈ ({Uᶜ} : Set (Set G))
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨inside,outside⟩
      by_contra different
      have other : Vᶜ ≠ U := by
        intro eq
        apply different
        simpa only [compl_compl] using congrArg Compl.compl eq
      by_cases same : V = U
      · exact newOpp (same ▸ inside)
      · exact outside ((unchanged V same other).mpr inside)
    · rintro rfl
      exact ⟨new,oldOpp⟩

theorem difference_of_flip_pattern {a b : Orientation seeds} {J : Finset (Set G)}
    (inside : ∀ U∈J,U∈a.chosen) (read : ∀ U,U∈b.chosen ↔ flipChoice a J U) :
    a.chosen\b.chosen=(J : Set (Set G)) := by
  classical
  ext U
  change (U∈a.chosen ∧ U∉b.chosen) ↔ U∈J
  have noBoth (ha : U∈a.chosen) : Uᶜ∉J :=
    fun mem=>(a.opposite U (a.contained ha)).mp (inside Uᶜ mem) ha
  constructor
  · rintro ⟨ha,hn⟩
    by_contra out
    exact hn ((read U).mpr (Or.inl ⟨ha,out⟩))
  · intro u
    have ha := inside U u
    refine ⟨ha,?_⟩
    intro yes
    exact ((read U).mp yes).elim (fun keep=>keep.2 u) (noBoth ha)

/-- A function that is invariant across adjacent vertices of a dual
cell takes the same value at any two of its vertices. -/
theorem eq_on_dual_cell {C : Finset (Orientation seeds)} {W : Type}
    (cube : IsDualCube C) (f : Orientation seeds → W)
    (same : ∀ x ∈ C, ∀ y ∈ C, (dualGraph seeds).Adj x y → f x = f y)
    {x y : Orientation seeds} (hx : x ∈ C) (hy : y ∈ C) : f x = f y := by
  classical
  obtain ⟨o,base,F,valid,realizes,patterns⟩ := cube
  have byPattern (S : Finset (Set G)) : S ⊆ F →
      ∀ u ∈ C, (∀ V,V ∈ u.chosen ↔ flipChoice o S V) → f u = f o := by
    induction S using Finset.induction_on with
    | empty =>
        intro _ u _ pattern
        have eq : u = o := by
          apply Orientation.ext_chosen
          ext U
          simpa [flipChoice] using pattern U
        rw [eq]
    | insert t S fresh ih =>
        intro subset u inside pattern
        have fit : S ⊆ F := (Finset.subset_insert _ _).trans subset
        obtain ⟨v,hv,reads⟩ := realizes S fit
        have edge := adjacent_insert_flip o v u S t
          (valid t (subset (Finset.mem_insert_self _ _))) fresh reads pattern
        exact (same v hv u inside edge).symm.trans (ih fit v hv reads)
  obtain ⟨S,fit,first⟩ := patterns x hx
  obtain ⟨R,fitR,last⟩ := patterns y hy
  exact (byPattern S fit x hx first).trans (byPattern R fitR y hy last).symm

end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.eq_on_dual_cell
