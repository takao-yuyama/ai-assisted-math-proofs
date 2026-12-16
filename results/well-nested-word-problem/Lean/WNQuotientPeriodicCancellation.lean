import WNQuotientFourBlockTransfer
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Remove arbitrarily long powers of a fixed period from a sequence of
accepted words. Only finitely many conjugates are tested for each fixed
substitution. The exponents may vary without any bound. -/
namespace WellNestedWordProblem.Quotient.PeriodicCancellation
open Filter
open scoped Filter
variable {G Q I : Type} [Group G] [Group Q]

def expand (period : G) (n : Nat→Nat) : List G→G
  | [] => 1
  | a::as => a*period^(n 0)*expand period (fun j => n (j+1)) as

def conjugates (period : G) (left : G) : List G→List G
  | [] => []
  | a::as => ((left*a)*period*(left*a)⁻¹)::conjugates period (left*a) as

theorem correction (S : Subgroup G) (period : G) (p : G) (as : List G) (n : Nat→Nat)
    (all : ∀t∈conjugates period p as,t∈S) :
    (p*expand period n as)*(p*as.prod)⁻¹∈S := by
  induction as generalizing p n with
  | nil => simp [expand]
  | cons a as ih =>
    have head := all ((p*a)*period*(p*a)⁻¹) (by simp [conjugates])
    have tail := ih (p*a) (fun j => n (j+1)) (fun t ht => all t (by simp [conjugates,ht]))
    have power := S.pow_mem head (n 0)
    have eq : ((p*a)*period*(p*a)⁻¹)^(n 0)=(p*a)*period^(n 0)*(p*a)⁻¹ := by
      exact (map_pow (MulAut.conj (p*a)) period (n 0)).symm
    rw [eq] at power
    have both := S.mul_mem power tail
    convert both using 1; simp [expand,mul_assoc]

theorem all_fixed (q : G→*Q) (x : G) (hx : q x=1) (p : G) (as : List G) :
    ∀t∈conjugates x p as,q t=1 := by
  induction as generalizing p with
  | nil => simp [conjugates]
  | cons a as ih =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl|other
    · simp [hx]
    · exact ih (p*a) t other

theorem extract {F : Filter I} (q : G→*Q) (S : I→Subgroup G)
    (local_ : ∀g:G,∀ᶠ i in F,g∈S i ↔ q g=1) (period : G) (unit : q period=1)
    (as : List G) (n : I→Nat→Nat) (hit : ∃ᶠ i in F,expand period (n i) as ∈ S i) :
    q as.prod=1 := by
  have tested (xs : List G) : ∀ᶠi in F,∀g∈xs,q g=1 → g∈S i := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      filter_upwards [local_ a,ih] with i head tail
      intro g mem yes
      rcases List.mem_cons.mp mem with rfl|inside
      · exact head.mpr yes
      · exact tail g inside yes
  have fixed := tested (conjugates period 1 as)
  obtain ⟨i,⟨word,all⟩,base⟩ := ((hit.and_eventually fixed).and_eventually (local_ as.prod)).exists
  apply base.mp
  have rem := correction (S i) period 1 as (n i) (fun t ht => all t ht (all_fixed q period unit 1 as t ht))
  simp only [one_mul] at rem
  have inv := (S i).mul_mem ((S i).inv_mem rem) word
  simpa [mul_assoc] using inv

#print axioms extract
end WellNestedWordProblem.Quotient.PeriodicCancellation
