import WNExchangeBaseline
import WNExchangeMixed

/-! Fixed baseline all-corner success implies the normalized identity for
every ordered subproduct of the actual independent donor changes. -/
namespace WellNestedWordProblem.Exchange.AllProducts
open WellNestedWordProblem.Exchange.Baseline WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Box
variable {T H G : Type} [Group G]

def alternatives (f : T→G) : G → List (T×T) → List G
  | _,[] => []
  | p,(a,b)::ys => conjugate p (f b*(f a)⁻¹)::alternatives f (p*f a) ys

def picked : List G → List Bool → List G
  | [],_ | _,[] => []
  | z::zs,b::bs => if b then z::picked zs bs else picked zs bs

omit [Group G] in
@[simp] theorem picked_none (xs : List G) : picked xs [] = [] := by cases xs <;> rfl

def setup (f : T→G) : List (T×T) → List Bool → List (G×G×Bool)
  | [],_ => []
  | (a,b)::ys,[] => (f a,f b,false)::setup f ys []
  | (a,b)::ys,s::ss => (f a,f b,s)::setup f ys ss

theorem recorded (f : T→G) (p : G) (qs : List (T×T)) (bits : List Bool) :
    changes p (setup f qs bits) = picked (alternatives f p qs) bits ∧
    (setup f qs bits).map Prod.fst = (select qs []).map f ∧
    (setup f qs bits).map (fun t => if t.2.2 then t.2.1 else t.1) = (select qs bits).map f := by
  induction qs generalizing p bits with
  | nil => simp [setup,select,changes,picked,alternatives]
  | cons t qs ih =>
    obtain ⟨a,b⟩ := t
    cases bits with
    | nil => simpa [setup,select,picked,alternatives,changes] using ih (p*f a) []
    | cons s bs => cases s <;> simpa [setup,select,picked,alternatives,changes] using ih (p*f a) bs

theorem product_eq (f : T→G) (qs : List (T×T)) (bits : List Bool) :
    (picked (alternatives f 1 qs) bits).prod * ((select qs []).map f).prod = ((select qs bits).map f).prod := by
  obtain ⟨a,b,c⟩ := recorded f 1 qs bits
  have eq := changed_product (1:G) (setup f qs bits)
  rw [a,b,c] at eq
  rw [eq]; simp [conjugate,mul_assoc]

def test (f : T→G) (qs : List (T×T)) (coeff : List (Bool×G)) := ∀ bs : List Bool,
  ((conjugators ((select qs []).map f).prod 1 coeff).map (fun p =>
    conjugate p.1 (signed p.2 (picked (alternatives f 1 qs) bs).prod))).prod = 1

theorem test_of_every (f : T→G) (qs : List (T×T)) (coeff : List (Bool×G)) (goal : G)
    (all : Every qs (fun ys => equation coeff (ys.map f).prod = goal)) : test f qs coeff := by
  intro bs
  apply normalized_unit
  rw [product_eq]
  exact (at_choice _ _ all bs).trans (at_choice _ _ all []).symm

theorem fixed_test [Fintype T] [Fintype H] (laws : List (Law T)) (h : Law H) (f : T→G)
    (coeff : H→List (Bool×G)) (target : H→G) :
    ∃ base : List T, base.length=laws.length ∧
      (sample laws (fun t => h.avg (fun s => indicator (equation (coeff s) (t.map f).prod=target s))))^(2^laws.length) ≤
      sample laws (fun donor => h.avg (fun s => indicator (test f (base.zip donor) (coeff s)))) := by
  obtain ⟨base,len,lower⟩ := fixed_baseline laws h (fun s ys => equation (coeff s) (ys.map f).prod=target s)
  refine ⟨base,len,lower.trans (sample_mono _ _ _ (fun donor => avg_mono _ (fun s => ?_)))⟩
  classical
  by_cases all : Every (base.zip donor) (fun ys => equation (coeff s) (ys.map f).prod=target s)
  · simp [indicator,all,test_of_every _ _ _ _ all]
  · simp [indicator,all]; split <;> norm_num

#print axioms fixed_test
end WellNestedWordProblem.Exchange.AllProducts
