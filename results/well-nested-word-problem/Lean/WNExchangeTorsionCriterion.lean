import WNExchangeTorsionBall
import WNExchangeRadius

/-! The signed-equation concentration estimate, specialized to positive
words, implies precisely the torsion-finiteness input of the classification.
An arbitrary finite monoid marking is converted to its symmetric radius-one
Cayley-ball alphabet with an identity letter. -/
namespace WellNestedWordProblem.Exchange.TorsionCriterion
open WNPlane WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.TorsionBall PolynomialGrowth
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] projectInstance

def Concentration : Prop := ∀ (G T : Type) [Group G] [Finite T] [Nonempty T] (e : T→G)
  (gen : Generating e) (mark : T), e mark=1 → IsWellNestedMCFL {w | value e w=1} → ProductConcentration e (norm gen)

private theorem read_value {G T : Type} [Group G] (ev : T→G) (u : List T) : read ev u=value ev u := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (ev a*·) ih

/-- The positive-equation and periodic-record laws already imply
finiteness, without assuming the group has a grammar of its own. -/
theorem finite_of_laws {X T : Type} [Group X] {ev:T→X} (m:Marking ev) (tor:IsMulTorsion X)
    (laws : ∀ (V : Type) [Finite V] [Nonempty V] (e : V→X) (gen : Generating e) (mark:V),e mark=1 →
      WellNestedWordProblem.Exchange.TorsionRecord.TorsionRecordLaw e ∧ ProductConcentration e (norm gen)) : Finite X := by
  classical
  let _ : Finite T := finite_of_list m.letters m.all
  let S : Set X := Set.range ev
  have sf : S.Finite := Set.finite_range _
  let V := cayleyBall S 1
  let _ : Fintype V := (finite_cayleyBall sf 1).fintype
  let e : V→X := Subtype.val
  let mark : V := ⟨1,one_mem_cayleyBall _ _⟩
  let _ : Nonempty V := ⟨mark⟩
  let letter (t : T) : V := ⟨ev t,mem_cayleyBall_one_of_mem (show ev t∈S from ⟨t,rfl⟩)⟩
  have gen : Generating e := by
    constructor
    · intro x; obtain ⟨u,hu⟩ := m.generates x
      refine ⟨u.map letter,?_⟩; rw [read_value] at hu
      simpa [WellNestedWordProblem.Exchange.Word.value,letter,e,Function.comp_def] using hu
    · intro a; exact ⟨⟨(a.val)⁻¹,inv_mem_cayleyBall S a.property⟩,rfl⟩
  have sc : Subgroup.closure S=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨l,rfl⟩ := m.generates x
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons a l ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a,rfl⟩) (ih trivial)
  have sym (x : X) (mem : x∈S ∨ x⁻¹∈S) : ∃ a : V,e a=x := by
    rcases mem with yes|rev
    · exact ⟨⟨x,mem_cayleyBall_one_of_mem yes⟩,rfl⟩
    · exact ⟨⟨x,by simpa using inv_mem_cayleyBall S (mem_cayleyBall_one_of_mem rev)⟩,rfl⟩
  let _ : Group.FG X := fg_of_marking m
  let iso := (Subgroup.topEquiv : (⊤ : Subgroup X) ≃* X).symm
  let _ : Group.FG (⊤ : Subgroup X) := Group.fg_of_surjective (f:=iso.toMonoidHom) iso.surjective
  obtain ⟨record,concentration⟩ := laws V e gen mark rfl
  have relative := WellNestedWordProblem.Exchange.TorsionBall.relative_of_law e record (norm gen) (alphabet_bound gen)
    concentration mark rfl S sf sym ⊤ (tor.subgroup _)
  have _ : Finite (⊤ : Subgroup X) := finite_of_relative_torsion sf sc ⊤ relative (tor.subgroup _)
  exact Finite.of_injective iso iso.injective

theorem torsion_finite (con : Concentration) : TorsionFiniteWP := by
  intro X T group ev m wn tor
  classical
  apply finite_of_laws m tor
  intro V fv nv e gen mark unit
  let _ : Fintype V := Fintype.ofFinite V
  have pulled := word_problem_pull m (Finset.univ : Finset V).toList (by simp) e wn
  change IsWellNestedMCFL {w | read e w=(1:X)} at pulled
  have wp : IsWellNestedMCFL {w | value e w=(1:X)} := by simpa only [read_value] using pulled
  exact ⟨WellNestedWordProblem.Exchange.TorsionRecord.torsion_record e wp,con X V e gen mark unit wp⟩

#print axioms torsion_finite
end WellNestedWordProblem.Exchange.TorsionCriterion
