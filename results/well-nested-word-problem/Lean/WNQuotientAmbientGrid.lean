import WNQuotientFixedGrid
import WNQuotientGridConcentration

/-! Lift the arbitrary finite quotient alphabet to the actual ambient
grammar. The padded terminal alphabet also covers the trivial marking. -/
namespace WellNestedWordProblem.Quotient.FixedGrid
open WellNestedMCFG WNPlane WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction WellNestedWordProblem.Quotient.RowCensus
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G] {ev:T→G}

theorem ambient_grid_of_census (all:∀{U S N:Type} (Γ:Grammar (Tag U S) N),CensusLaw Γ)
    (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) : WellNestedWordProblem.Quotient.PeriodicBank.QuotientGridLaw G := by
  classical
  intro F K _ norm apart _ U _ _ b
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
  choose a lift using fun u=>QuotientGroup.mk'_surjective (almost (action F K norm)) (b u)
  obtain ⟨_,Γ,wn,lang⟩ := WellNestedWordProblem.Quotient.TaggedGrammar.grammar mark padded F a
  have spell (t:K) : ∃w:List (Option T),WellNestedWordProblem.Exchange.Word.value val w=(t:G) := by
    obtain ⟨w,hit⟩ := generation t
    exact ⟨w,(ShortCoset.read_eval val w).symm.trans hit⟩
  have law := grid (all Γ) wn norm apart a lang spell
  simpa only [show (fun u=>QuotientGroup.mk' (almost (action F K norm)) (a u))=b from funext lift] using law

#print axioms ambient_grid_of_census
end WellNestedWordProblem.Quotient.FixedGrid
