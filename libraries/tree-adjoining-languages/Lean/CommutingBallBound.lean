import ComparisonBallPools
import ComparisonPolynomial
import InterchangeBound

/-! A uniform bound on the smaller ball section of any two elementwise
commuting subgroups, in the given terminal alphabet of the head grammar. -/

namespace TreeAdjoiningLanguages.CommutingBallBound

open MullerSchupp.GroupComparisons MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.ComparisonTableWords TreeAdjoiningLanguages.ComparisonBallPools
open MullerSchupp.ParentCosets (Subgroup)
open MullerSchupp.HeadSimulation (HeadRules)
variable {G T N : Type} [GroupLaw G] {ev : T → G} {h : HeadRules N T} {start : N}
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

theorem comparison_bound (sym : Symmetric ev) (wp : WordProblem ev h start)
    (names : List N) (allNames : ∀ A, A ∈ names) (H K : Subgroup G)
    (commute : ∀ x, H.mem x → ∀ y, K.mem y → x ⋆ y = y ⋆ x)
    (m L : Nat) (xs ys : List G) (nx : xs.Nodup) (ny : ys.Nodup)
    (hx : ∀ x ∈ xs, H.mem x ∧ InBall ev L x) (hy : ∀ y ∈ ys, K.mem y ∧ InBall ev L y)
    (largeH : (L+1)*2^(8*m-1) < xs.length) (largeK : (L+1)*2^(8*m-1) < ys.length) :
    2^((m+3)/4) ≤ (31*names.length)*(5*m*(4*L)+1)^4 := by
  obtain ⟨P,hp,wpH⟩ := pool_of_ball sym H xs L _ nx hx largeH
  obtain ⟨Q,hq,wpK⟩ := pool_of_ball sym K ys L _ ny hy largeK
  obtain ⟨f⟩ := TreeAdjoiningLanguages.VaryingComparisons.four_exists m _ _ P.distinct Q.distinct hp hq
  have positive := positive_width P (Nat.lt_of_le_of_lt (Nat.two_pow_pos _) hp)
  obtain ⟨k,e⟩ : ∃ k, P.width+Q.width = k+1 := ⟨P.width+Q.width-1,by omega⟩
  have counted := TreeAdjoiningLanguages.InterchangeBound.interchange_bound (h := h) (start := start)
    (rowOrder m) (code sym P Q f) (fun r c b => (code_length sym P Q f r c b).trans e)
    names allNames (order_perm m) (fun bits => (wp _).trans (exact_table sym P Q f commute bits))
  apply Nat.le_trans counted
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

/-- The constant and exponent do not depend on the subgroups. Cardinality is
expressed for arbitrary duplicate-free lists, so no choice of a full ball
enumeration is needed. -/
theorem uniform_polynomial (sym : Symmetric ev) (wp : WordProblem ev h start)
    (names : List N) (allNames : ∀ A, A ∈ names) :
    ∃ D d, ∀ (H K : Subgroup G),
      (∀ x, H.mem x → ∀ y, K.mem y → x ⋆ y = y ⋆ x) →
      ∀ L (xs ys : List G), xs.Nodup → ys.Nodup →
      (∀ x ∈ xs, H.mem x ∧ InBall ev L x) → (∀ y ∈ ys, K.mem y ∧ InBall ev L y) →
      min xs.length ys.length ≤ D*(L+1)^d := by
  obtain ⟨D,d,select⟩ := TreeAdjoiningLanguages.ComparisonPolynomial.choose_columns (31*names.length)
  refine ⟨D,d,?_⟩
  intro H K commute L xs ys nx ny hx hy
  obtain ⟨m,_,explode,price⟩ := select L
  by_cases a : (L+1)*2^(8*m-1) < xs.length
  · by_cases b : (L+1)*2^(8*m-1) < ys.length
    · exact False.elim ((Nat.not_lt_of_ge (comparison_bound sym wp names allNames H K commute m L xs ys nx ny hx hy a b)) explode)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.le_of_not_gt b) price)
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.le_of_not_gt a) price)

end TreeAdjoiningLanguages.CommutingBallBound
