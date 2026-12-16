import DifferenceWeakGrowth
import NilpotentCenterReduction
import HeadCollapse

namespace TreeAdjoiningLanguages.OneSideStructure
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.CheckedPathLanguages TreeAdjoiningLanguages.IntrinsicWeakGrowth MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.HeadFrames
open MullerSchupp.CenterCommensurator TreeAdjoiningLanguages.NilpotentCenterReduction TreeAdjoiningLanguages.DifferenceWeakGrowth MullerSchupp.HeadSimulation
variable {G T N : Type} [GroupLaw G] {ev : T → G} {h : HeadRules N T} {start : N}

/-- The sole external group-growth input in this reduction. -/
def KleinerTheorem (G : Type) [GroupLaw G] :=
  ∀ P : Subgroup G, KleinerHypothesis P.mem → VirtuallyNilpotent P

theorem one_side [DecidableEq N] (kleiner : KleinerTheorem G) (central : CentralFiniteIndex G)
    (a : Alphabet ev) (wp : WordProblem ev h start) (base : Bases h start)
    (book : FiniteRules h) (names : List N) (allNames : ∀ A, A ∈ names) (A : N) :
    VirtuallyCyclic (H ev base A) ∨ VirtuallyCyclic (K ev base A) := by
  have vc (P : Subgroup G) (hyp : KleinerHypothesis P.mem) : VirtuallyCyclic P.mem := by
    exact vc_of_virtually_nilpotent central P ⟨hyp.choose,hyp.choose_spec.1⟩ (kleiner P hyp)
  exact (kleiner_side a wp base book names allNames A).imp (vc (HG ev base A)) (vc (KG ev base A))

theorem finite_cfg {l n : Nat} (ev : Fin l → G) (h : HeadRules (Fin n) (Fin l)) (s : Fin n)
    (a : Alphabet ev) (wp : WordProblem ev h s) (base : Bases h s) (book : FiniteRules h)
    (kleiner : KleinerTheorem G) (central : CentralFiniteIndex G)
    (localVC : ∀ z : G, InfiniteOrder z → LocallyVC (commensurator z)) :
    TreeAdjoiningLanguages.HeadCollapse.HasFiniteCFG (fun w => read ev w = GroupLaw.one) :=
  TreeAdjoiningLanguages.HeadCollapse.finite_cfg_of_two_conditions ev h s base wp
    (fun A _ _ => one_side kleiner central a wp base book (List.finRange n) List.mem_finRange A) localVC

end TreeAdjoiningLanguages.OneSideStructure
