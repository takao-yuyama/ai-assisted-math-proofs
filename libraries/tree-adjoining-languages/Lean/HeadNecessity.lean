import OneSideStructure
import OrdinaryOneSide
import MarkedHeadTransfer
import CentralGridProof
import HeadCyclicDistortion
import ReducedHead
import CFAlphabetImage

/-! From the word problem of the original finitely generated group to the
central-grid conclusion, and then to a finite CFG for that same word problem. -/
namespace TreeAdjoiningLanguages.HeadNecessity
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences MullerSchupp.CenterGeometry MullerSchupp.HeadLanguage MullerSchupp.ParentCosets
open TreeAdjoiningLanguages.MarkedHeadTransfer TreeAdjoiningLanguages.OneSideStructure
variable {G T : Type} [GroupLaw G] {ev : T → G}
local notation "𝟙" => GroupLaw.one

def NoDecomposition := ∀ j, ¬ TreeAdjoiningLanguages.KSObstruction.Decomp (TreeAdjoiningLanguages.KSObstruction.atCut 0) j j (TreeAdjoiningLanguages.KSObstruction.atCut 87)

theorem central_index (no : NoDecomposition) (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙)) :
    MullerSchupp.CenterCommensurator.CentralFiniteIndex G := by
  apply MullerSchupp.CenterQuotient.central_finite_index
  intro xs z hz inf central
  let H := MullerSchupp.CenterCommensurator.subgroupOn xs
  let c : Carrier xs := ⟨z,hz⟩
  let mH := marking xs c
  obtain ⟨n,h,s,wp⟩ := subgroup_head m tal xs c
  have original : WordProblem (eval c) h s := wp
  have infH : InfiniteOrder c := by
    intro k hk one
    have e := congrArg (MullerSchupp.CenterQuotient.includeSubgroup H).map one
    rw [(MullerSchupp.CenterQuotient.includeSubgroup H).power] at e
    exact inf k hk e
  obtain ⟨C,I,linear⟩ := TreeAdjoiningLanguages.HeadCyclicDistortion.arbitrary_linear mH original
    (List.finRange n) List.mem_finRange c infH
  let base := TreeAdjoiningLanguages.ReducedHead.bases (TreeAdjoiningLanguages.ReducedHead.root_useful original)
  exact TreeAdjoiningLanguages.CentralGridProof.no_infinite_quotient no mH c (MullerSchupp.CenterQuotient.central_subgroup hz central)
    (.axis false) rfl linear base (TreeAdjoiningLanguages.ReducedHead.preserves_word_problem original)
    (TreeAdjoiningLanguages.ReducedHead.vertices (List.finRange n)) (TreeAdjoiningLanguages.ReducedHead.cover_vertices _ List.mem_finRange)

def Side (G : Type) [GroupLaw G] := ∀ {T N : Type} [DecidableEq N] {ev : T → G}
  {h : HeadRules N T} {s : N}, MullerSchupp.CenterCommensurator.CentralFiniteIndex G → TreeAdjoiningLanguages.IntrinsicWeakGrowth.Alphabet ev →
  WordProblem ev h s → ∀ base : Bases h s, FiniteRules h → ∀ ns : List N, (∀ a, a ∈ ns) → ∀ A,
  MullerSchupp.CheckedPathLanguages.VirtuallyCyclic (H ev base A) ∨ MullerSchupp.CheckedPathLanguages.VirtuallyCyclic (K ev base A)

private theorem finite_cfg_of_side {l : Nat} {ev : Fin l → G}
    (no : NoDecomposition) (side : Side G) (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙)) :
    TreeAdjoiningLanguages.HeadCollapse.HasFiniteCFG (fun w => read ev w=𝟙) := by
  classical
  have central := central_index no m tal
  obtain ⟨n,h,s,head⟩ := tal
  have original : WordProblem ev h s := head
  let base := TreeAdjoiningLanguages.ReducedHead.bases (TreeAdjoiningLanguages.ReducedHead.root_useful original)
  let names := TreeAdjoiningLanguages.ReducedHead.vertices (h := h) (start := s) (List.finRange n)
  have allNames := TreeAdjoiningLanguages.ReducedHead.cover_vertices (h := h) (start := s) (List.finRange n) List.mem_finRange
  have wp := TreeAdjoiningLanguages.ReducedHead.preserves_word_problem original
  have book := MullerSchupp.HeadRegular.bookOfFinite (TreeAdjoiningLanguages.ReducedHead.rules h s) names allNames (List.finRange l) List.mem_finRange
  exact TreeAdjoiningLanguages.HeadCollapse.finite_cfg_of_named_conditions ev _ _ names allNames base wp
    (fun A _ _ => side central (alphabet m) wp base book names allNames A)
    (TreeAdjoiningLanguages.HeadCyclicDistortion.local_vc m original (List.finRange n) List.mem_finRange central)

theorem finite_cfg_from_head {l : Nat} {ev : Fin l → G}
    (no : NoDecomposition) (kleiner : KleinerTheorem G) (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙)) :
    TreeAdjoiningLanguages.HeadCollapse.HasFiniteCFG (fun w => read ev w=𝟙) :=
  finite_cfg_of_side no (fun central => one_side kleiner central) m tal

theorem finite_cfg_of_ordinary_gromov {l : Nat} {ev : Fin l → G}
    (no : NoDecomposition) (gromov : TreeAdjoiningLanguages.OrdinaryOneSide.GromovTheorem G) (m : Marking ev)
    (tal : IsHeadLanguage (fun w => read ev w=𝟙)) : TreeAdjoiningLanguages.HeadCollapse.HasFiniteCFG (fun w => read ev w=𝟙) :=
  finite_cfg_of_side no (fun central => TreeAdjoiningLanguages.OrdinaryOneSide.one_side no gromov central) m tal

private theorem read_mapped {S U : Type} {G : Type} [GroupLaw G] (value : U → G) (f : S → U)
    (w : List S) : read value (w.map f) = read (fun t => value (f t)) w := by
  induction w with
  | nil => rfl
  | cons t w ih => exact congrArg (GroupLaw.mul (value (f t))) ih

private theorem cfl_on_marking
    (prove : ∀ {l : Nat} {e : Fin l → G}, Marking e → IsHeadLanguage (fun w => read e w=𝟙) →
      TreeAdjoiningLanguages.HeadCollapse.HasFiniteCFG (fun w => read e w=𝟙)) (m : Marking ev)
    (tal : IsHeadLanguage (fun w => read ev w=𝟙)) : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙) := by
  classical
  let ts := m.letters
  let index (t : T) := (List.mem_iff_get.mp (m.all t)).choose
  have decode (t : T) : ts.get (index t)=t := (List.mem_iff_get.mp (m.all t)).choose_spec
  have decoded (w : List T) : (w.map index).map ts.get=w := by
    induction w with
    | nil => rfl
    | cons t w ih => simp only [List.map_cons,decode,ih]
  let value (i : Fin ts.length) : G := ev (ts.get i)
  let mm : Marking value := {
    letters := List.finRange ts.length, all := List.mem_finRange
    symmetric := by
      intro i
      obtain ⟨t,e⟩ := m.symmetric (ts.get i)
      exact ⟨index t,by simpa only [value,decode] using e⟩
    generates := by
      intro x; obtain ⟨w,e⟩ := m.generates x
      exact ⟨w.map index,(read_mapped ev ts.get (w.map index)).symm.trans (by rw [decoded,e])⟩ }
  let identity : Hom G G := ⟨id,rfl,fun _ _ => rfl⟩
  have head := pull_marking m mm identity (fun e => e) tal
  have cf := TreeAdjoiningLanguages.HeadCollapse.cfl_of_finite_cfg (prove mm head)
  have mapped := TreeAdjoiningLanguages.CFAlphabetImage.image cf ts.get
  apply MullerSchupp.CheckedPathLanguages.isContextFree_congr _ mapped
  intro w
  constructor
  · rintro ⟨v,e,rfl⟩
    exact (read_mapped ev ts.get v).trans e
  · intro e
    refine ⟨w.map index,?_,decoded w⟩
    rw [← read_mapped ev ts.get,decoded,e]

theorem cfl_from_head (no : NoDecomposition) (kleiner : KleinerTheorem G) (m : Marking ev)
    (tal : IsHeadLanguage (fun w => read ev w=𝟙)) : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙) :=
  cfl_on_marking (fun mm => finite_cfg_from_head no kleiner mm) m tal

theorem cfl_of_side (no : NoDecomposition) (side : Side G) (m : Marking ev)
    (tal : IsHeadLanguage (fun w => read ev w=𝟙)) : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙) :=
  cfl_on_marking (fun mm => finite_cfg_of_side no side mm) m tal

/-- It is enough to classify the finitely generated, polynomial-growth
subgroups of this particular marked group. -/
theorem head_iff_cfl_of_polynomial_cyclic (no : NoDecomposition)
    (vc : ∀ V : Subgroup G, TreeAdjoiningLanguages.OrdinaryDifferenceGrowth.OrdinaryGrowth V.mem →
      MullerSchupp.CheckedPathLanguages.VirtuallyCyclic V.mem) (m : Marking ev) :
    IsHeadLanguage (fun w => read ev w=𝟙) ↔ MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙) :=
  ⟨cfl_on_marking (fun mm => finite_cfg_of_side no
    (fun center => TreeAdjoiningLanguages.OrdinaryOneSide.one_side_of_cyclic no vc center) mm) m,MullerSchupp.HeadLanguage.of_isContextFree⟩

theorem head_iff_cfl_of_ordinary_gromov (no : NoDecomposition) (gromov : TreeAdjoiningLanguages.OrdinaryOneSide.GromovTheorem G)
    (m : Marking ev) : IsHeadLanguage (fun w => read ev w=𝟙) ↔ MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙) :=
  ⟨cfl_on_marking (fun mm => finite_cfg_of_ordinary_gromov no gromov mm) m,MullerSchupp.HeadLanguage.of_isContextFree⟩

theorem head_iff_cfl (no : NoDecomposition) (kleiner : KleinerTheorem G) (m : Marking ev) :
    IsHeadLanguage (fun w => read ev w=𝟙) ↔ MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙) :=
  ⟨cfl_from_head no kleiner m,MullerSchupp.HeadLanguage.of_isContextFree⟩

end TreeAdjoiningLanguages.HeadNecessity
