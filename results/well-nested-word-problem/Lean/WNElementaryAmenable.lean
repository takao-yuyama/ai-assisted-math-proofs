import WNElementaryTransfer
import WNFreeIndex

/-! Elementary amenability in its extension and directed-union construction.
A group is the directed union of its finitely generated subgroups. -/
namespace WellNestedWordProblem.ElementaryAmenable
open WellNestedWordProblem.ElementaryTransfer WNPlane PolynomialGrowth
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance

inductive Elementary : (Q : Type) → [Group Q] → Prop
  | finite (Q : Type) [Group Q] [Finite Q] : Elementary Q
  | abelian (Q : Type) [Group Q] [IsMulCommutative Q] : Elementary Q
  | extension {A Q : Type} [Group A] [Group Q] (f : A→*Q) (sur : Function.Surjective f)
      (kernel : Elementary f.ker) (quotient : Elementary Q) : Elementary A
  | localPieces {Q : Type} [Group Q] (pieces : ∀ J : Subgroup Q,J.FG → Elementary J) : Elementary Q

theorem controls {Q : Type} [Group Q] (e : Elementary Q) : Controls Q := by
  induction e with
  | finite => exact of_finite _
  | abelian => exact of_abelian _
  | extension f sur _ _ hk hq => exact WellNestedWordProblem.ElementaryTransfer.extension f hk hq
  | localPieces _ ih => exact of_local ih

theorem virtually_cyclic {G T : Type} [Group G] {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (e : Elementary G) :
    Group.IsVirtuallyCyclic G := (polynomial_growth_iff_vc (self_growth m wp (controls e)) m).mp wp

theorem classification {G T : Type} [Group G] {ev : T→G} (m : Marking ev) (e : Elementary G) :
    (WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1} ↔ Group.IsVirtuallyCyclic G) := by
  have vc (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) := virtually_cyclic m wp e
  exact ⟨⟨fun wp => (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp ((virtually_nilpotent_iff (vc wp).isVirtuallyNilpotent m).mp wp),
    fun fr => WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr fr)⟩,
    ⟨vc,fun cyc => (virtually_nilpotent_iff_vc cyc.isVirtuallyNilpotent m).mpr cyc⟩⟩

#print axioms classification
end WellNestedWordProblem.ElementaryAmenable
