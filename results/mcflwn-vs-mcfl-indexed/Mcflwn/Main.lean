import Mcflwn.Exclusion
import Mcflwn.CopyMCFG
import Mcflwn.CopyEDT
import Mcflwn.EDTIndexed

/-! Strict inclusion of well-nested MCFLs in the intersection of MCFLs
with the indexed languages, witnessed on six letters. -/
namespace Mcflwn

open WellNestedMCFG

theorem isMCFLOfFanout_two_copyLanguage : IsMCFLOfFanout 2 copyLanguage := by
  let n := Fintype.card CopyMCFG.N
  have h : n ≠ 0 := Fintype.card_pos.ne'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  let f : CopyMCFG.N ≃ Fin (k+1) :=
    (Fintype.equivFin _).trans (finCongr hk)
  refine ⟨k,reindex CopyMCFG.grammar f,?_,(language_reindex _ _).trans CopyMCFG.language_eq_copyLanguage⟩
  intro A
  change CopyMCFG.arity (f.symm A) ≤ 2
  cases f.symm A <;> simp [CopyMCFG.arity]

theorem isEDT0L_copyLanguage : IsEDT0L copyLanguage := by
  refine ⟨CopyEDT.system, ?_⟩
  ext w
  exact CopyEDT.mem_language_iff w

theorem isIndexed_copyLanguage : IsIndexed copyLanguage := isEDT0L_copyLanguage.isIndexed

theorem isMCFLOfFanout_two_and_isEDT0L_and_isIndexed_and_not_isWellNestedMCFL_copyLanguage :
    IsMCFLOfFanout 2 copyLanguage ∧ IsEDT0L copyLanguage ∧
      IsIndexed copyLanguage ∧ ¬ IsWellNestedMCFL copyLanguage :=
  ⟨isMCFLOfFanout_two_copyLanguage, isEDT0L_copyLanguage, isIndexed_copyLanguage,
    not_isWellNestedMCFL_copyLanguage⟩

theorem isWellNestedMCFL_ssubset_isMCFL_inter_isIndexed_letter :
    {L : Set (List Letter) | IsWellNestedMCFL L} ⊂
      {L | IsMCFL L} ∩ {L | IsIndexed L} := by
  refine ⟨fun _ h => isMCFL_and_isIndexed_of_isWellNestedMCFL h, ?_⟩
  intro h
  exact not_isWellNestedMCFL_copyLanguage (h (show copyLanguage ∈ {L | IsMCFL L} ∩ {L | IsIndexed L} from
    ⟨⟨2, isMCFLOfFanout_two_copyLanguage⟩, isIndexed_copyLanguage⟩))

/-- A language together with its finite terminal alphabet. -/
structure FiniteLanguage where
  alphabet : Type
  finite_alphabet : Finite alphabet
  words : Set (List alphabet)

/-- Strict inclusion of language classes when the finite alphabet may vary. -/
theorem isWellNestedMCFL_ssubset_isMCFL_inter_isIndexed :
    {L : FiniteLanguage | IsWellNestedMCFL L.words} ⊂
      {L | IsMCFL L.words} ∩ {L | IsIndexed L.words} := by
  constructor
  · intro L h
    let : Finite L.alphabet := L.finite_alphabet
    exact isMCFL_and_isIndexed_of_isWellNestedMCFL h
  · intro h
    let L : FiniteLanguage := ⟨Letter, inferInstance, copyLanguage⟩
    exact not_isWellNestedMCFL_copyLanguage (h (show L ∈ {L | IsMCFL L.words} ∩ {L | IsIndexed L.words} from
      ⟨⟨2, isMCFLOfFanout_two_copyLanguage⟩, isIndexed_copyLanguage⟩))

end Mcflwn
