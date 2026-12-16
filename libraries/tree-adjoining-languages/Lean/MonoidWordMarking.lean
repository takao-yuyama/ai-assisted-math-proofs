import TreeAdjoiningEquivalence
import FreeWordProblem

namespace TreeAdjoiningLanguages.MonoidWordMarking

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read read_append)
open TreeAdjoiningLanguages.ElementaryTAG (IsTAL)
open MullerSchupp.HeadLanguage (IsHeadLanguage)
open MullerSchupp.FreeWordProblem (Signed signs all_signs letter)

variable {G T U : Type} [GroupLaw G] {ev : T → G} {value : U → G}
local notation "𝟙" => GroupLaw.one

/-- All group elements have a representative in the free monoid on this
finite alphabet. An inverse need not itself be the value of a single letter. -/
structure Marking (ev : T → G) where
  letters : List T
  all : ∀ t, t ∈ letters
  generates : ∀ g, ∃ w, read ev w = g

def ofSymmetric (m : MullerSchupp.CenterGeometry.Marking ev) : Marking ev :=
  ⟨m.letters,m.all,m.generates⟩

def symmetrize (m : Marking ev) : MullerSchupp.CenterGeometry.Marking (letter ev) where
  letters := signs m.letters
  all := all_signs m.all
  symmetric a := by
    obtain ⟨b,s⟩ := a
    refine ⟨MullerSchupp.FreeWordProblem.flip (b,s),?_⟩
    cases s <;> simp [MullerSchupp.FreeWordProblem.flip,letter,MullerSchupp.PathGrowth.inv_invol]
  generates g := by
    obtain ⟨w,rfl⟩ := m.generates g
    refine ⟨w.map (fun t => (t,false)),?_⟩
    induction w with
    | nil => rfl
    | cons t w ih => exact congrArg (GroupLaw.mul (ev t)) ih

/-- Replace each target letter by a word with the same group value. The
inverse homomorphism can erase letters representing the identity. -/
theorem transfer (m : Marking ev) (us : List U) (allU : ∀ t, t ∈ us)
    (tal : IsHeadLanguage (fun w => read ev w = 𝟙)) : IsHeadLanguage (fun w => read value w = 𝟙) := by
  let repr (t : U) := (m.generates (value t)).choose
  have evalRepr (t : U) : read ev (repr t) = value t := (m.generates _).choose_spec
  have evalWord (w : List U) : read ev (w.flatMap repr) = read value w := by
    induction w with
    | nil => rfl
    | cons t w ih => simp only [List.flatMap_cons,read_append,MullerSchupp.GrammarDifferences.read,evalRepr,ih]
  obtain ⟨n,h,s,exact⟩ := TreeAdjoiningLanguages.MarkedHeadTransfer.inverse_head tal m.letters m.all us allU repr
  exact ⟨n,h,s,fun w => (exact w).trans (by change (read ev (w.flatMap repr) = 𝟙) ↔ _; rw [evalWord])⟩

theorem same_tal (m : Marking ev) (a : Marking value) :
    IsTAL (fun w => read ev w = 𝟙) ↔ IsTAL (fun w => read value w = 𝟙) := by
  rw [TreeAdjoiningLanguages.Equivalence.isTAL_iff_isHeadLanguage m.letters m.all,
      TreeAdjoiningLanguages.Equivalence.isTAL_iff_isHeadLanguage a.letters a.all]
  exact ⟨transfer m a.letters a.all,transfer a m.letters m.all⟩

theorem signed_tal (m : Marking ev) :
    IsTAL (fun w => read ev w = 𝟙) ↔ IsTAL (fun w => read (letter ev) w = 𝟙) :=
  same_tal m (ofSymmetric (symmetrize m))

end TreeAdjoiningLanguages.MonoidWordMarking
