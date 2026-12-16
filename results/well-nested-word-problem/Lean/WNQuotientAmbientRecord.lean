import WNQuotientPeriodicRecord
import WNPlaneSyllableDifferences

/-! The almost-action quotient has the torsion-record law over every
finite alphabet, by lifting its letters individually to the normalizer. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WNPlane WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open WellNestedWordProblem.Exchange.TorsionRecord (TorsionRecordLaw)
attribute [local instance] WNPlane.projectInstance
variable {G T U:Type} [Group G] {ev:T→G}

theorem ambient_record (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (F K:Subgroup G) (norm:F≤Subgroup.normalizer (K:Set G)) (apart:Disjoint F K) [Finite U]
    (b:U→F⧸almost (action F K norm)) : TorsionRecordLaw b := by
  classical
  let _ : Finite T := finite_of_list m.letters m.all
  let _ : Fintype (Option T) := Fintype.ofFinite _
  let _ : Fintype U := Fintype.ofFinite _
  let val : Option T→G := Option.elim' 1 ev
  let alphabet := (Finset.univ:Finset (Option T)).toList
  have generation (g:G) : ∃w:List (Option T),read val w=g := by
    obtain ⟨w,eq⟩ := m.generates g
    refine ⟨w.map some,?_⟩
    simpa [ShortCoset.read_eval,val,List.map_map,Function.comp_def] using eq
  let mark : Marking val := ⟨alphabet,by simp [alphabet],generation⟩
  have padded := word_problem_pull m alphabet mark.all val wp
  let q := QuotientGroup.mk' (almost (action F K norm))
  choose a lift using fun u=>QuotientGroup.mk'_surjective (almost (action F K norm)) (b u)
  obtain ⟨n,Γ,wn,lang⟩ := WellNestedWordProblem.Quotient.TaggedGrammar.grammar mark padded F a
  have spell (t:K) : ∃w:List (Option T),WellNestedWordProblem.Exchange.Word.value val w=(t:G) := by
    obtain ⟨w,hit⟩ := generation t
    exact ⟨w,(ShortCoset.read_eval val w).symm.trans hit⟩
  have law := quotient_record wn norm apart a lang spell
  simpa only [show (fun u=>QuotientGroup.mk' (almost (action F K norm)) (a u))=b from funext lift] using law

#print axioms ambient_record
end WellNestedWordProblem.Quotient.PeriodicBank
