import WNPlaneCyclicMinimal
import Mathlib.Data.List.Chain

/-! The two signed expansions at each position of a shortest relation.
Each signed row and its parent inverse form a reduced circular subword. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {G : Type} [Group G]

theorem sep_chain (w : List G) : separated w ↔ w.IsChain (fun a b => ¬Related a b) := by
  induction w with
  | nil => simp [separated]
  | cons a w ih =>
    cases w with
    | nil => simp [separated]
    | cons b l => simpa only [separated,List.isChain_cons_cons] using and_congr_right (fun (_ : ¬Related a b) => ih)

theorem double_sep (a b : G) (w : List G)
    (no : NoShortIdentity G (a::(w++[b])).length)
    (s : separated (a::(w++[b]))) (live : ∀g∈a::(w++[b]),InfiniteOrder g)
    (unit : ∀n:ℕ,pure (a::(w++[b])) n=1) :
    separated ((a::(w++[b]))++(a::(w++[b]))) := by
  have apart := endpoints_distinct a b w no s live unit
  apply (sep_chain _).mpr
  apply ((sep_chain _).mp s).append ((sep_chain _).mp s)
  intro x hx y hy
  have eqx : x=b := by
    change x∈((a::w)++[b]).getLast? at hx
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
    exact (show b=x by simpa using hx).symm
  have eqy : y=a := (show a=y by simpa using hy).symm
  exact eqx ▸ eqy ▸ fun h => apart (MullerSchupp.ParentCosets.related_symm h)

theorem signed_reduce (w : List G) (s : separated w) : separated (w.reverse.map (·⁻¹)) := by
  apply (sep_chain _).mpr
  apply List.isChain_map_of_isChain (R:=fun a b : G => ¬Related a b)
  · intro a b h e
    apply h
    exact MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (inverse_line _))
      (MullerSchupp.ParentCosets.related_trans e (inverse_line _))
  · apply List.isChain_reverse.mpr
    exact ((sep_chain _).mp s).imp (fun {_ _} h e => h (MullerSchupp.ParentCosets.related_symm e))

theorem rotation_sep (p q : List G) (x : G)
    (s : separated ((p++x::q)++(p++x::q))) :
    separated ((q++p)++[x]) ∧ separated ((q++p).reverse.map (·⁻¹)++[x⁻¹]) := by
  let R := fun a b : G => ¬Related a b
  have chain := (sep_chain _).mp s
  have inside : (((p++[x])++((q++p)++[x]))++q).IsChain R := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,R] using chain
  have around : (p++((x::(q++p))++x::q)).IsChain R := by
    simpa only [List.append_assoc,List.cons_append,R] using chain
  refine ⟨(sep_chain _).mpr inside.left_of_append.right_of_append,?_⟩
  simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil] using
    signed_reduce (x::(q++p)) ((sep_chain _).mpr around.right_of_append.left_of_append)

theorem pure_product (w : List G) (n : ℕ) : pure w n=(w.map (·^n)).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => change MullerSchupp.ParentCosets.pow a n * pure w n = a^n * _; rw [natPow_project,ih]; rfl

theorem row_powers (p q : List G) (x : G) (unit : ∀n,pure (p++x::q) n=1) (n : ℕ) :
    pure (q++p) n=(x⁻¹)^n ∧ pure ((q++p).reverse.map (·⁻¹)) n=x^n := by
  have u := unit n
  rw [pure_product] at u
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons] at u
  let P := (p.map (·^n)).prod
  let Q := (q.map (·^n)).prod
  have rot : Q*P=(x^n)⁻¹ := by
    change P*(x^n*Q)=1 at u
    have v := congrArg (fun g => P⁻¹*g*P) u
    have v' : x^n*(Q*P)=1 := by simpa [mul_assoc] using v
    exact (eq_inv_of_mul_eq_one_right v')
  have direct : pure (q++p) n=(x⁻¹)^n := by simpa only [pure_product,List.map_append,List.prod_append,inv_pow] using rot
  refine ⟨direct,?_⟩
  rw [pure_product,List.map_map]
  have eq (l : List G) : (l.reverse.map ((fun g:G => g^n) ∘ (·⁻¹))).prod=((l.map (·^n)).prod)⁻¹ := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Function.comp_apply,ih,inv_pow,mul_inv_rev]
  rw [eq,←pure_product,direct,inv_pow,inv_inv]

#print axioms rotation_sep
end WNPlane.ShortCoset
