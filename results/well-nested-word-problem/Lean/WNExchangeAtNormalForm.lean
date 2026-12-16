import WNExchangeRunsMap
import WNExchangeSliceProbability
import WNExchangeDonorModel

/-! The normalized coefficients of the actual field data are the evaluated
coefficients of a single equation over the original outside space. Every
consecutive opposite-sign difference has the original small atom. -/
namespace WellNestedWordProblem.Exchange.AtNormalForm
open WellNestedWordProblem.Exchange.RunsMap WellNestedWordProblem.Exchange.OriginalSwitches WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.IndexedCoefficients WellNestedWordProblem.Exchange.DonorModel
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.PaddedModel WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.GrammarStep
variable {G H X : Type} [Group G] {d : Nat} {sg : Fin d→Bool} {g : Grid d sg}

def originalSlots (first : H→G) (cf : H→Fin d→G) (sg : Fin d→Bool) :=
  (true,first)::WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (fun j z => cf z j)

def remaining (x : G) (first : H→G) (cf : H→Fin d→G) (sg : Fin d→Bool) :=
  conjugators (fixed x) (fixed x*first) (WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (fun j z => cf z j))

theorem full (x : G) (first : H→G) (cf : H→Fin d→G) :
    conjugators (fixed x) 1 (originalSlots first cf sg)=(1,true)::remaining x first cf sg := by
  simp [originalSlots,remaining,conjugators,signed]

theorem evaluate (x p : H→G) (qs : List (Bool×(H→G))) (s : H) :
    (conjugators x p qs).map (letter (fun z => z s))=
      conjugators (x s) (p s) (qs.map (fun z => (z.1,z.2 s))) := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨b,c⟩ := q
    cases b <;> simp [conjugators,letter,signed,ih]

theorem coeff_at (x : G) (first : H→G) (cf : H→Fin d→G) (i : Fin d) (s : H) :
    coeff (fixed x) (fixed x*first) sg (fun j z => cf z j) i s = coeff x (x*first s) sg (cf s) i := by
  have eq := evaluate (fixed x) (fixed x*first) (WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (fun j z => cf z j)) s
  simp only [WellNestedWordProblem.Exchange.IndexedCoefficients.original,List.map_ofFn,Function.comp_def,fixed,Pi.mul_apply] at eq
  have l := congrArg (fun xs : List (G×Bool) => xs[i.val]?) eq
  simp only [List.getElem?_map] at l
  have L := lt_of_lt_of_eq i.isLt (size (fixed x) (fixed x*first) sg (fun j z => cf z j)).symm
  have R := lt_of_lt_of_eq i.isLt (size x (x*first s) sg (cf s)).symm
  change ((conjugators (fixed x) (fixed x*first) (WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (fun j z => cf z j)))[i.val]?).map (letter (fun z => z s)) =
    (conjugators x (x*first s) (WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (cf s)))[i.val]? at l
  rw [List.getElem?_eq_getElem L,List.getElem?_eq_getElem R] at l
  exact congrArg Prod.fst (Option.some.inj l)

theorem literal (x : G) (first : H→G) (cf : H→Fin d→G) :
    (List.finRange d).map (fun i => (fun z => coeff x (x*first z) sg (cf z) i,sg i))=remaining x first cf sg := by
  unfold remaining
  rw [←indexed (fixed x) (fixed x*first) sg (fun j z => cf z j)]
  apply List.map_congr_left; intro i _
  exact Prod.ext (funext (fun s => (coeff_at x first cf i s).symm)) rfl

theorem switch_atoms [Fintype H] (h : Law H) (δ : ℝ) (x : G) (first : H→G) (cf : H→Fin d→G)
    (small : ∀z∈WellNestedWordProblem.Exchange.OriginalSwitches.original (originalSlots first cf sg),Atom h δ z.2) :
    ∀z∈deltas ((1,true)::remaining x first cf sg),Atom h δ z.2 := by
  rw [←full,normalized]
  intro z mem
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,c⟩ := q
  cases b
  · exact small _ m
  · exact fixed_conjugate h δ x (small _ m)

theorem field_letters (f Z : R g→X→G) (bs : R g→X) (first : H→G) (cf : H→Fin d→G) (J : Finset (Fin d)) :
    letters (WellNestedWordProblem.Exchange.CornerNode.jobs (fun i z => (values f Z bs first cf).coeff z i) sg J) =
      remaining (x₀ f bs) first cf sg := by
  simpa [letters,WellNestedWordProblem.Exchange.CornerNode.jobs,List.map_map,Function.comp_def,values] using literal (x₀ f bs) first cf

#print axioms switch_atoms
#print axioms field_letters
end WellNestedWordProblem.Exchange.AtNormalForm
