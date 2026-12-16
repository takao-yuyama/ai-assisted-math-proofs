import Mathlib.Combinatorics.SimpleGraph.Ends.Properties

/-! A finite vertex frontier separates two infinite vertex sets exactly when
the graph has at least two ends. The converse uses the eventual ranges of the
finite complement-component system. -/

namespace WellNestedWordProblem.GraphEnds

open CategoryTheory Set

variable {V : Type} (D : SimpleGraph V)

/-- All endpoints of edges whose endpoints lie on opposite sides of the cut. -/
def frontier (S : Set V) : Set V :=
  {u | ∃ v, D.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)}

/-- A partition of the vertices into two infinite sides, with finite frontier. -/
structure FiniteCut (S : Set V) : Prop where
  leftInfinite : S.Infinite
  rightInfinite : Sᶜ.Infinite
  finiteFrontier : (frontier D S).Finite

variable {D}

theorem FiniteCut.crossing_mem {S : Set V} {u v : V} (adj : D.Adj u v)
    (crossing : ¬ (u ∈ S ↔ v ∈ S)) : u ∈ frontier D S :=
  ⟨v, adj, crossing⟩

theorem exists_obstacle_of_end_ne {a b : D.end} (ne : a ≠ b) :
    ∃ B : Finset V, a.val (Opposite.op B) ≠ b.val (Opposite.op B) := by
  by_contra! same
  apply ne
  apply Subtype.ext
  funext F
  exact same F.unop

open SimpleGraph in
/-- Distinct ends give an infinite component with infinite complement. Any
crossing edge is incident to the finite deleted set. -/
theorem finite_cut_of_nontrivial_end [D.LocallyFinite] (ends : Nontrivial D.end) :
    ∃ S, FiniteCut D S := by
  classical
  let _ := ends
  obtain ⟨a,b,ne⟩ := exists_pair_ne D.end
  obtain ⟨B, distinct⟩ := exists_obstacle_of_end_ne ne
  let C := a.val (Opposite.op B)
  let E := b.val (Opposite.op B)
  have disjoint : Disjoint C.supp E.supp := ComponentCompl.pairwise_disjoint distinct
  refine ⟨C.supp, D.end_componentCompl_infinite a _, ?_, ?_⟩
  · exact (D.end_componentCompl_infinite b _).mono
      (fun _ hv hu => Set.disjoint_left.mp disjoint hu hv)
  · apply (B.finite_toSet.union (B.finite_toSet.biUnion (fun u _ =>
      Set.toFinite (D.neighborSet u)))).subset
    rintro u ⟨v,adj,crossing⟩
    by_cases hu : u ∈ B
    · exact Or.inl hu
    by_cases hv : v ∈ B
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v,hv,adj.symm⟩)
    · exact (crossing ⟨fun h => ComponentCompl.mem_of_adj u v h hv adj,
        fun h => ComponentCompl.mem_of_adj v u h hu adj.symm⟩).elim

open SimpleGraph in
/-- Every infinite complement component in a preconnected locally finite graph
is realized as the component of an end at the given finite obstacle. -/
theorem exists_end_at_component [D.LocallyFinite] (connected : D.Preconnected)
    {B : Finset V} (C : D.ComponentCompl B) (infinite : C.supp.Infinite) :
    ∃ e : D.end, e.val (Opposite.op B) = C := by
  classical
  let _ : Fact D.Preconnected := ⟨connected⟩
  let _ : Infinite C.supp := infinite.to_subtype
  let _ : Infinite V := Infinite.of_injective (fun v : C.supp => v.val) Subtype.val_injective
  let F := D.componentComplFunctor
  let _ (K) : Finite (F.obj K) := D.componentComplFunctor_finite K
  let _ (K) : Nonempty (F.obj K) := D.componentComplFunctor_nonempty_of_infinite K
  have mittag : F.IsMittagLeffler :=
    F.isMittagLeffler_of_exists_finite_range (fun K => ⟨K,𝟙 K,Set.toFinite _⟩)
  let _ (K) : Nonempty (F.toEventualRanges.obj K) := F.toEventualRanges_nonempty mittag K
  let target : F.toEventualRanges.obj (Opposite.op B) :=
    ⟨C,(D.infinite_iff_in_eventualRange C).mp infinite⟩
  obtain ⟨e,atTarget⟩ := F.toEventualRanges.eval_section_surjective_of_surjective
    (F.surjective_toEventualRanges mittag) (Opposite.op B) target
  exact ⟨F.toEventualRangesSectionsEquiv e, congrArg Subtype.val atTarget⟩

open SimpleGraph in
theorem exists_infinite_component_in [D.LocallyFinite] (connected : D.Preconnected)
    (B : Finset V) (S : Set V) (infinite : S.Infinite)
    (constant : ∀ u ∉ B, ∀ v ∉ B, D.Adj u v → (u ∈ S ↔ v ∈ S)) :
    ∃ C : D.ComponentCompl B, C.supp.Infinite ∧ C.supp ⊆ S := by
  classical
  let _ : Fact D.Preconnected := ⟨connected⟩
  let side := ComponentCompl.lift (G := D) (K := (B : Set V)) (fun {v} _ => v ∈ S)
    (fun {_ _} hu hv adj => propext (constant _ hu _ hv adj))
  by_contra missing
  let I := {C : D.ComponentCompl B // C.supp ⊆ S}
  have finite (C : I) : C.val.supp.Finite := by
    by_contra h
    exact missing ⟨C.val,h,C.property⟩
  have finiteUnion : (⋃ C : I, C.val.supp).Finite := Set.finite_iUnion finite
  apply infinite.sdiff B.finite_toSet
  apply finiteUnion.subset
  rintro u ⟨hu,huB⟩
  let C := D.componentComplMk huB
  have contained : C.supp ⊆ S := by
    rintro v ⟨hv,belongs⟩
    have eq : (v ∈ S) = (u ∈ S) := congrArg side belongs
    exact eq.mpr hu
  exact Set.mem_iUnion.mpr ⟨⟨C,contained⟩,D.componentComplMk_mem huB⟩

open SimpleGraph in
theorem FiniteCut.exists_separated_components [D.LocallyFinite] {S : Set V}
    (cut : FiniteCut D S) (connected : D.Preconnected) :
    ∃ B : Finset V, ∃ C E : D.ComponentCompl B,
      C.supp.Infinite ∧ C.supp ⊆ S ∧ E.supp.Infinite ∧ E.supp ⊆ Sᶜ := by
  classical
  let B := cut.finiteFrontier.toFinset
  have constant (u : V) (hu : u ∉ B) (v : V) (_ : v ∉ B) (adj : D.Adj u v) :
      u ∈ S ↔ v ∈ S := by
    by_contra h
    exact hu (cut.finiteFrontier.mem_toFinset.mpr (FiniteCut.crossing_mem adj h))
  obtain ⟨C,infC,left⟩ := exists_infinite_component_in connected B S cut.leftInfinite constant
  obtain ⟨E,infE,right⟩ := exists_infinite_component_in connected B Sᶜ cut.rightInfinite
    (fun u hu v hv adj => not_congr (constant u hu v hv adj))
  exact ⟨B,C,E,infC,left,infE,right⟩

open SimpleGraph in
theorem nontrivial_end_of_finite_cut [D.LocallyFinite] (connected : D.Preconnected)
    {S : Set V} (cut : FiniteCut D S) : Nontrivial D.end := by
  obtain ⟨B,C,E,infC,left,infE,right⟩ := cut.exists_separated_components connected
  obtain ⟨a,ha⟩ := exists_end_at_component connected C infC
  obtain ⟨b,hb⟩ := exists_end_at_component connected E infE
  refine ⟨⟨a,b,fun same => ?_⟩⟩
  have eq : C = E := ha.symm.trans ((congrArg (fun e : D.end => e.val (Opposite.op B)) same).trans hb)
  obtain ⟨u,hu⟩ := C.nonempty
  exact right (eq ▸ hu) (left hu)

theorem nontrivial_end_iff_finite_cut [D.LocallyFinite] (connected : D.Preconnected) :
    Nontrivial D.end ↔ ∃ S, FiniteCut D S :=
  ⟨finite_cut_of_nontrivial_end, fun ⟨_,cut⟩ => nontrivial_end_of_finite_cut connected cut⟩

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.nontrivial_end_iff_finite_cut
