import CommutingFactorGrid
import OrdinaryDifferenceGrowth
import HeadCollapse

namespace TreeAdjoiningLanguages.OrdinaryOneSide
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.HeadFrames MullerSchupp.HeadSimulation
open TreeAdjoiningLanguages.IntrinsicWeakGrowth TreeAdjoiningLanguages.OrdinaryDifferenceGrowth TreeAdjoiningLanguages.NilpotentCenterReduction MullerSchupp.CenterCommensurator
variable {G T N : Type} [GroupLaw G] {ev : T → G} {h : HeadRules N T} {start : N}

/-- Ordinary polynomial growth: one generating set and uniform estimates for
all its intrinsic radii. -/
def GromovTheorem (G : Type) [GroupLaw G] :=
  ∀ H : Subgroup G, OrdinaryGrowth H.mem → VirtuallyNilpotent H

theorem one_side_of_cyclic [DecidableEq N]
    (no : ∀ j, ¬ TreeAdjoiningLanguages.KSObstruction.Decomp (TreeAdjoiningLanguages.KSObstruction.atCut 0) j j (TreeAdjoiningLanguages.KSObstruction.atCut 87))
    (vc : ∀ V : Subgroup G, OrdinaryGrowth V.mem → VirtuallyCyclic V.mem) (center : CentralFiniteIndex G)
    (a : Alphabet ev) (wp : WordProblem ev h start) (base : Bases h start) (book : FiniteRules h)
    (names : List N) (allNames : ∀ A, A ∈ names) (A : N) :
    VirtuallyCyclic (H ev base A) ∨ VirtuallyCyclic (K ev base A) := by
  classical
  have other := nonfg_side a wp base book names allNames A
  by_cases fh : MullerSchupp.PathGrowth.FinitelyGenerated (H ev base A)
  · by_cases fk : MullerSchupp.PathGrowth.FinitelyGenerated (K ev base A)
    · let mark : MullerSchupp.CenterGeometry.Marking ev := ⟨a.letters,a.allLetters,fun t => ⟨a.bar t,a.inverse _⟩,a.generates⟩
      have tal := MullerSchupp.HeadLanguage.of_named h start names allNames wp
      exact TreeAdjoiningLanguages.CommutingFactorGrid.one_vc_of_fg no center mark tal (HG ev base A) (KG ev base A) fh fk
        (fun _ x _ y => difference_groups_commute ev base wp.sound x y)
    · exact Or.inl (vc (HG ev base A) (other.2 fk))
  · exact Or.inr (vc (KG ev base A) (other.1 fh))

theorem one_side [DecidableEq N]
    (no : ∀ j, ¬ TreeAdjoiningLanguages.KSObstruction.Decomp (TreeAdjoiningLanguages.KSObstruction.atCut 0) j j (TreeAdjoiningLanguages.KSObstruction.atCut 87))
    (gromov : GromovTheorem G) (center : CentralFiniteIndex G)
    (a : Alphabet ev) (wp : WordProblem ev h start) (base : Bases h start) (book : FiniteRules h)
    (names : List N) (allNames : ∀ A, A ∈ names) (A : N) :
    VirtuallyCyclic (H ev base A) ∨ VirtuallyCyclic (K ev base A) := by
  classical
  have vc (V : Subgroup G) (bound : OrdinaryGrowth V.mem) : VirtuallyCyclic V.mem :=
    vc_of_virtually_nilpotent center V ⟨bound.choose,bound.choose_spec.1⟩ (gromov V bound)
  exact one_side_of_cyclic no vc center a wp base book names allNames A

theorem finite_cfg {l n : Nat} (ev : Fin l → G) (h : HeadRules (Fin n) (Fin l)) (s : Fin n)
    (a : Alphabet ev) (wp : WordProblem ev h s) (base : Bases h s) (book : FiniteRules h)
    (no : ∀ j, ¬ TreeAdjoiningLanguages.KSObstruction.Decomp (TreeAdjoiningLanguages.KSObstruction.atCut 0) j j (TreeAdjoiningLanguages.KSObstruction.atCut 87))
    (gromov : GromovTheorem G) (center : CentralFiniteIndex G)
    (localVC : ∀ z : G, InfiniteOrder z → LocallyVC (commensurator z)) :
    TreeAdjoiningLanguages.HeadCollapse.HasFiniteCFG (fun w => read ev w = GroupLaw.one) :=
  TreeAdjoiningLanguages.HeadCollapse.finite_cfg_of_two_conditions ev h s base wp
    (fun A _ _ => one_side no gromov center a wp base book (List.finRange n) List.mem_finRange A) localVC

end TreeAdjoiningLanguages.OrdinaryOneSide
