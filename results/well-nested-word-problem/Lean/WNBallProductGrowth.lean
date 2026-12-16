import WNProductGrowth
import WNPlaneTransport
import WNPlaneAbelian
import PolynomialGrowth.Basic

/-! The one-cut inequality for arbitrary finite subsets of any fixed finite
Cayley marking, with uniform constants and no restriction on the subgroup. -/
namespace WellNestedWordProblem.BallProductGrowth
open WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Commuting WNPlane PolynomialGrowth
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open scoped Pointwise
attribute [local instance] projectInstance
variable {G T : Type} [Group G]

theorem factor_bound (k D q : Nat) : ∃ C : Nat, 0<C ∧ ∀ d,
    factor k D (q*(2*d+1))≤C*(d+1)^(2*k+1) := by
  let a := 2*q+1
  let b := (k+1)*a^2+1
  let C := (D+1)*a*(k+1)*b^k
  refine ⟨C,by dsimp [C,a,b]; positivity,?_⟩
  intro d
  let z := d+1
  let n := q*(2*d+1)
  have m : n+1 ≤ a*z := by dsimp [n,a,z]; nlinarith
  have inside : (k+1)*((n+1)*(n+1))+1 ≤ b*z^2 := by
    calc
      _ ≤ (k+1)*((a*z)*(a*z))+1 := by gcongr
      _ ≤ b*z^2 := by dsimp [b,z]; nlinarith
  change factor k D n ≤ C*z^(2*k+1)
  unfold factor
  calc
    _ ≤ (D+1)*(a*z*((k+1)*(b*z^2)^k)) := by gcongr; omega
    _ = C*z^(2*k+1) := by dsimp [C]; rw [mul_pow,←pow_mul,pow_succ]; ring

private theorem read_value {V : Type} (e : V→G) (w : List V) : read e w=value e w := by
  induction w with
  | nil => rfl
  | cons x xs ih => change e x*read e xs=e x*value e xs; rw [ih]

private theorem spell (S : Set G) {d : Nat} {x : G} (hx : x∈cayleyBall S d) :
    ∃ w : List (cayleyBall S 1), w.length=d ∧ value Subtype.val w=x := by
  obtain ⟨l,ld,letters,prod⟩ := hx
  let mark : cayleyBall S 1 := ⟨1,one_mem_cayleyBall _ _⟩
  have ok (a) (ha : a∈l) : a∈cayleyBall S 1 := by
    rcases letters a ha with gen|inv
    · exact mem_cayleyBall_one_of_mem gen
    · simpa using inv_mem_cayleyBall S (mem_cayleyBall_one_of_mem inv)
  let v := l.attach.map (fun a => (⟨a.val,ok _ a.property⟩ : cayleyBall S 1))
  refine ⟨v++List.replicate (d-l.length) mark,?_,?_⟩
  · simp [v]; omega
  · simp [v,value,mark,List.map_map,Function.comp_def,prod]

theorem ball_product_bound [DecidableEq G] {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (S : Set G) (sf : S.Finite) :
    ∃ q C p : Nat, 2≤q ∧ 0<C ∧ ∀ X : Finset G, ∀ d : Nat,
      (↑X : Set G) ⊆ cayleyBall S d →
      X.card^2 ≤ C*(d+1)^p*(X^q).card := by
  classical
  let V := cayleyBall S 1
  let _ : Fintype V := (finite_cayleyBall sf 1).fintype
  let mark : V := ⟨1,one_mem_cayleyBall _ _⟩
  let _ : Nonempty V := ⟨mark⟩
  let e : V→G := Subtype.val
  have pull := word_problem_pull m (Finset.univ : Finset V).toList (by simp) e wp
  change WellNestedMCFG.IsWellNestedMCFL {w | read e w=(1:G)} at pull
  have wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w=1} := by
    simpa only [read_value] using pull
  obtain ⟨q,k,D,hq,cut⟩ := WellNestedWordProblem.ProductGrowth.product_bound e mark rfl wn
  obtain ⟨C,hC,pol⟩ := factor_bound k D q
  refine ⟨q,C,2*k+1,hq,hC,?_⟩
  intro X d rad
  choose pos lp vp using fun x : X => spell S (rad x.property)
  choose neg ln vn using fun x : X => spell S (inv_mem_cayleyBall S (rad x.property))
  exact (cut X d pos neg lp ln vp vn).trans (Nat.mul_le_mul_right _ (pol _))

#print axioms ball_product_bound
end WellNestedWordProblem.BallProductGrowth
