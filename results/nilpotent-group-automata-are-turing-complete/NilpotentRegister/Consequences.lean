import NilpotentRegister.PairedSimulation
import NilpotentRegister.EngelSubquotient
import NilpotentRegister.Counterexample

/-! Recognition theorems for the register groups used in the README. -/

namespace NilpotentRegister

/-- A fixed finitely generated nilpotent group of class three recognizes all and only
the recursively enumerable languages over every finite alphabet. -/
theorem exists_finitelyGenerated_nilpotent_group_of_class_three :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3 ∧
      ∀ (A : Type) [Finite A] (L : Language A),
        (∃ m : BlindGroupAutomaton A G, m.accepts = L) ↔ L.IsRecursivelyEnumerable := by
  have : Group.FG E := Group.closure_finite_fg _
  refine ⟨E × E, inferInstance, inferInstance, inferInstance, ?_, fun _ _ L => ?_⟩
  · rw [Group.nilpotencyClass_prod, E.nilpotencyClass_eq_three, max_self]
  · exact E.exists_blindGroupAutomaton_iff_isRecursivelyEnumerable L

/-- The same recognition power is already attained by a three-generator subgroup
of the five-dimensional upper unitriangular integer group. -/
theorem exists_three_generator_subgroup_unitriangular_five :
    ∃ (G : Subgroup (unitriangular 5)) (s : Fin 3 → unitriangular 5),
      G = Subgroup.closure (Set.range s) ∧ Group.nilpotencyClass G = 3 ∧
      ∀ (A : Type) [Finite A] (L : Language A),
        (∃ m : BlindGroupAutomaton A G, m.accepts = L) ↔ L.IsRecursivelyEnumerable := by
  exact ⟨PairedRegister.matrixGroup, _, PairedRegister.matrixGroup_eq_closure,
    PairedRegister.nilpotencyClass_matrixGroup, fun _ _ L =>
      PairedRegister.exists_blindGroupAutomaton_iff_isRecursivelyEnumerable L⟩

/-- Blind group automata over the direct square of any finitely generated
torsion-free nilpotent group of class at least three recognize exactly the RE languages. -/
theorem prod_exists_blindGroupAutomaton_iff_isRecursivelyEnumerable {N A : Type}
    [Group N] [Group.FG N] [Group.IsNilpotent N] [Finite A]
    (ht : ∀ x : N, IsOfFinOrder x → x = 1) (hc : 3 ≤ Group.nilpotencyClass N) (L : Language A) :
    (∃ m : BlindGroupAutomaton A (N × N), m.accepts = L) ↔ L.IsRecursivelyEnumerable := by
  constructor
  · rintro ⟨m, rfl⟩
    have : Group.IsFinitelyPresented (N × N) := isFinitelyPresented_of_isNilpotent _
    exact m.isRecursivelyEnumerable_accepts_of_hasREWordProblem
      (hasREWordProblem_of_isFinitelyPresented _)
  · intro hL
    obtain ⟨P, f, hf⟩ := exists_subgroup_surjective_E N ht hc
    have : Group.FG P := (Group.fg_iff_subgroup_fg P).mpr (fg_subgroup_of_isNilpotent P)
    let F := f.prodMap f
    have hF : Function.Surjective F := hf.prodMap hf
    obtain ⟨m, hm⟩ := (E.exists_blindGroupAutomaton_iff_isRecursivelyEnumerable L).mpr hL
    obtain ⟨n, hn⟩ := m.exists_accepts_eq_of_surjective F hF (fg_subgroup_of_isNilpotent _)
    let j := P.subtype.prodMap P.subtype
    exact ⟨n.mapWeights j, (n.accepts_mapWeights j
      (Subtype.val_injective.prodMap Subtype.val_injective)).trans (hn.trans hm)⟩

end NilpotentRegister
