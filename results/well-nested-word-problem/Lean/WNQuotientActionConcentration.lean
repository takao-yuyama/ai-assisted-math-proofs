import WNQuotientAmbientRecord
import WNExchangeTorsionFinite
import WNPlaneNormalizerDisjoint
import WNPlaneCommensurator

/-! Only positive-equation anticoncentration for the four-block quotient
remains in the finite-action argument. The finite periodic records are
derived directly from the ambient grammar. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WNPlane WNPlane.FreeLift WNPlane.VirtualCentralizer WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open WellNestedWordProblem.Exchange.TorsionBall WellNestedWordProblem.Exchange.Radius
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

def QuotientConcentration (G:Type) [Group G] : Prop :=
  ∀(F K:Subgroup G), F.FG→∀n:F≤Subgroup.normalizer (K:Set G), Disjoint F K→
    (∀J:Subgroup G,J≤K→J.FG→Finite J)→
    ∀(V:Type) [Finite V] [Nonempty V] (b:V→F⧸almost (action F K n)) (gen:Generating b)
      (mark:V),b mark=1→ProductConcentration b (WellNestedWordProblem.Exchange.Radius.norm gen)

theorem finite_quotient_of_concentration (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (con:QuotientConcentration G) (F K:Subgroup G) (fg:F.FG) (n:F≤Subgroup.normalizer (K:Set G))
    (apart:Disjoint F K) (local_:∀J:Subgroup G,J≤K→J.FG→Finite J) : Finite (F⧸almost (action F K n)) := by
  let _ : Group.FG F := (Group.fg_iff_subgroup_fg F).mpr fg
  let Q := F⧸almost (action F K n)
  obtain ⟨V,b,⟨mb⟩⟩ := fg_marking Q
  have torsion := (data_of_word_problem m wp F K fg n local_).2
  apply WellNestedWordProblem.Exchange.TorsionCriterion.finite_of_laws mb torsion
  intro U _ _ val gen mark one
  exact ⟨ambient_record m wp F K n apart val,con F K fg n apart local_ U val gen mark one⟩

theorem finite_action_of_concentration (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (con:QuotientConcentration G) : FiniteAction G := by
  intro H K fg n local_
  rcases normalizer_lifts WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite m wp H K fg n local_ with finite|lifted
  · exact finite
  · obtain ⟨L⟩ := lifted
    rw [←L.same_image]
    let _ : Group.FG L.sub := (Group.fg_iff_subgroup_fg L.sub).mpr L.fg
    let normal := L.below.trans n
    exact finite_image _ (data_of_word_problem m wp L.sub K L.fg normal local_).1
      (finite_quotient_of_concentration m wp con L.sub K L.fg normal L.apart local_)

#print axioms finite_quotient_of_concentration
#print axioms finite_action_of_concentration
end WellNestedWordProblem.Quotient.PeriodicBank
