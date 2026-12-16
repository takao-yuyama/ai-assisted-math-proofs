import WNExchangeCountingThreshold
import WNExchangeTorsionCriterion

/-! A torsion group with a well-nested multiple context-free word problem
is finite. The estimate is obtained for every positive word, then applied
to the periodic grammar record inside a torsion subgroup. -/
namespace WellNestedWordProblem.Exchange.TorsionFinite
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.TorsionCount WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Radius
open WellNestedWordProblem.Exchange.TorsionBall WellNestedWordProblem.Exchange.TorsionEquation WellNestedWordProblem.Exchange.ThresholdInduction WellNestedWordProblem.Exchange.PositiveChain WellNestedWordProblem.Exchange.Factorization
open WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.CountingThreshold WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.Chain
open WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.ThresholdBase WellNestedWordProblem.Exchange.TorsionCriterion

theorem concentration_of_thresholds {G T:Type} [Group G] (e:T→G) (gen:Generating e)
    (thresholds:∀k:Nat,∃L P:Nat,0<L ∧ 0<P ∧ Holds e (k+2) L P) : ProductConcentration e (norm gen) := by
  intro k
  obtain ⟨L,P,lpos,ppos,hold⟩ := thresholds k
  refine ⟨L,lpos,?_⟩
  intro B
  refine ⟨P,(2*(B+1))^P,P,?_⟩
  intro X _ _ w hw spell f hinj poly pos nz deg cost
  obtain ⟨chain,target,arity,sw,rad,low⟩ := compile e gen poly pos nz
  let Y := Fin L→X
  let v (z : Y) := WellNestedWordProblem.Exchange.TorsionBall.product f z
  let E (z : Y) := WellNestedWordProblem.Exchange.Mixed.read (v z) poly=1
  apply WellNestedWordProblem.Exchange.CountingThreshold.clear E w B P hw ppos
  intro K two size atoms
  let r := (B+1)*w
  have ge : w≤r := by dsimp [r]; rw [Nat.add_mul]; omega
  have budget : WellNestedWordProblem.Exchange.Positive.cost (norm gen) poly≤r := cost.trans (Nat.mul_le_mul_right w (Nat.le_succ _))
  have each (x : X) : Radius e r (f x) := by
    apply (has_norm gen _).mono
    change norm gen (value e (block hw spell x))≤r
    apply (alphabet_bound gen (block hw spell x)).trans
    simpa [block] using ge
  let F := direct (e:=e) (fun _ : Fin L => f) (fun _ => each) (fun _ z => (injective_atom f hinj z).trans atoms)
  have child := hold K two r size Unit Y (uniform Unit) v F chain (by omega) (WellNestedWordProblem.Exchange.ChainRadius.all_mono rad budget)
    (fun c mem => by simp [sw] at mem) (fun _ => target)
  have bound : chance (uniform Y) (fun y => run (v y) (point () chain)=target)≤K⁻¹ := by
    simpa [Law.avg,WellNestedWordProblem.Exchange.Probability.mean,uniform] using child
  exact (chance_mono _ (fun y yes => low _ yes)).trans bound

theorem concentration : Concentration := by
  intro G T _ _ _ e gen mark one wp
  exact concentration_of_thresholds e gen (all_degrees e mark one wp)

theorem torsion_finite : WNPlane.TorsionFiniteWP := WellNestedWordProblem.Exchange.TorsionCriterion.torsion_finite concentration

#print axioms concentration
#print axioms torsion_finite
end WellNestedWordProblem.Exchange.TorsionFinite
