import WNExchangePairLaw
import WNExchangeTraverseLaws
import WNExchangeDonors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn

/-! Uniform finite laws and ordered products of independent coordinates.
Grouping consecutive factors keeps the product pointwise, and evaluating
after any bijection preserves the entire probability law. -/
namespace WellNestedWordProblem.Exchange.UniformProducts
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.IndependentField WellNestedWordProblem.Exchange.Radius
variable {X Y I G T : Type} [Group G]

noncomputable def uniform (X : Type) [Fintype X] [Nonempty X] : Law X where
  atom _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

theorem uniform_equiv [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (e : X≃Y) (score : Y→ℝ) :
    (uniform X).avg (score ∘ e)=(uniform Y).avg score := by
  change (∑ x,(Fintype.card X : ℝ)⁻¹*score (e x))=∑ y,(Fintype.card Y : ℝ)⁻¹*score y
  rw [Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem law_ext [Fintype X] {a b : Law X} (eq : ∀x,a.atom x=b.atom x) : a=b := by
  cases a; cases b; congr 1; exact funext eq

theorem uniform_pi [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] :
    pi (fun _ : I => uniform X)=uniform (I→X) := by
  apply law_ext
  intro x
  simp [pi,uniform]

def product {L : Nat} (f : Fin L→X→G) (x : Fin L→X) := (List.ofFn (fun i => f i (x i))).prod

def index {t l : Nat} (i : Fin t) (j : Fin l) : Fin (t*l) := finProdFinEquiv (i,j)

def chop (t l : Nat) (X : Type) : (Fin (t*l)→X)≃(Fin t→Fin l→X) where
  toFun z i j := z (index i j)
  invFun z q := z (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  left_inv z := by funext q; exact congrArg z (finProdFinEquiv.apply_symm_apply q)
  right_inv z := by funext i j; simp [index]

theorem regroup (t l : Nat) (f : Fin (t*l)→X→G) (x : Fin (t*l)→X) :
    product f x=product (fun i z => product (fun j => f (index i j)) z) (chop t l X x) := by
  unfold product
  rw [List.ofFn_mul]
  simp only [List.prod_flatten,List.map_ofFn,Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i; congr 1; apply congrArg List.ofFn; funext j
  have same : (⟨i.val*l+j.val,by have := (index i j).isLt; simpa [index,finProdFinEquiv,Nat.mul_comm,Nat.add_comm] using this⟩ : Fin (t*l))=index i j := by
    apply Fin.ext; simp [index,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [same]; rfl

theorem product_radius {L r : Nat} {e : T→G} (f : Fin L→X→G) (rad : ∀i x,Radius e r (f i x)) (z : Fin L→X) :
    Radius e (L*r) (product f z) := by
  have eq := WellNestedWordProblem.Exchange.Radius.product (List.finRange L) (fun i => f i (z i)) (fun _ => r) (fun i _ => rad i _)
  simpa [product,List.ofFn_eq_map,List.map_const',List.sum_replicate_nat] using eq

theorem product_atom [Fintype X] [Nonempty X] {L : Nat} (positive : 0<L) (f : Fin L→X→G) (δ : ℝ)
    (small : ∀i g,mass (uniform X) (f i) g≤δ) : ∀g,mass (uniform (Fin L→X)) (product f) g≤δ := by
  classical
  cases L with
  | zero => omega
  | succ n =>
    intro g
    rw [←uniform_pi (I:=Fin (n+1))]
    unfold mass chance
    rw [WellNestedWordProblem.Exchange.TraverseLaws.cons_mean]
    rw [WellNestedWordProblem.Exchange.PairLaw.avg_swap]
    apply chance_bound; intro rest
    have prod (x : X) : product f (Fin.cons x rest)=f 0 x * product (fun i => f i.succ) rest := by
      simp [product,List.ofFn_succ]
    have I (x : X) : product f (Fin.cons x rest)=g ↔ f 0 x=g*(product (fun i => f i.succ) rest)⁻¹ := by
      rw [prod]; exact eq_mul_inv_iff_mul_eq.symm
    simpa only [I,mass,chance] using small 0 (g*(product (fun i => f i.succ) rest)⁻¹)

#print axioms regroup
#print axioms product_atom
end WellNestedWordProblem.Exchange.UniformProducts
