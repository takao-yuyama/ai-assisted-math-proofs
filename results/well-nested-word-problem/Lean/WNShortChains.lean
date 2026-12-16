import WNLocalGrowth

/-! In a subgroup with polynomial relative growth, a strictly ascending
chain cannot introduce a new element of only linear ambient length at
every level. -/
namespace WellNestedWordProblem.ShortChains
open PolynomialGrowth WNPlane
variable {G : Type} [Group G]

private theorem break_polynomial (C a p : Nat) : ∃n : Nat,C*(a*n^2+1)^p < 2^n := by
  let A := C*(a+1)^p
  let b := 2^(2*p)
  obtain ⟨j,ineq⟩ := WellNestedWordProblem.GrowthIteration.dominates (v:=(2:ℝ)) (by norm_num) (A:ℝ) (b:ℝ)
    (by positivity) (by positivity)
  have cutoff : A*b^j < 2^(2^j) := by exact_mod_cast ineq
  let n := 2^j
  have n1 : 1 ≤ n^2 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  have raw : a*n^2+1≤(a+1)*n^2 := by rw [Nat.add_mul,Nat.one_mul]; omega
  have he : (n^2)^p=b^j := by
    dsimp [n,b]
    simp only [←pow_mul]
    congr 1; ring
  refine ⟨n,lt_of_le_of_lt ?_ cutoff⟩
  refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left raw p)).trans_eq ?_
  rw [mul_pow,he]; dsimp [A]; ring

private def cube [DecidableEq G] (u : Nat→G) : Nat→Finset G
  | 0 => {1}
  | n+1 => cube u n ∪ ((cube u n).image (fun x => x*u n))

theorem stationary {S : Set G} (sf : S.Finite) (H : Subgroup G) (growth : RelativePolynomial S H)
    (J : Nat→Subgroup G) (step : ∀n,J n≤J (n+1)) (inH : ∀n,J n≤H) (a : Nat)
    (witness : ∀n,J n≠J (n+1) → ∃u∈J (n+1),u∉J n ∧ u∈cayleyBall S (a*(n+1))) :
    ∃n,J n=J (n+1) := by
  classical
  by_contra! strict
  choose u newmem outside radius using fun n => witness n (strict n)
  have generated (n : Nat) : (cube u n : Set G) ⊆ J n := by
    induction n with
    | zero => simp [cube]
    | succ n ih =>
      intro g hg
      rcases Finset.mem_union.mp hg with old|fresh
      · exact step n (ih old)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp fresh
        exact (J (n+1)).mul_mem (step n (ih hx)) (newmem n)
  have count (n) : (cube u n).card=2^n := by
    induction n with
    | zero => simp [cube]
    | succ n ih =>
      have disj : Disjoint (cube u n) ((cube u n).image (fun g => g*u n)) := by
        apply Finset.disjoint_left.mpr
        intro g hg hg'
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg'
        exact outside n (by simpa using (J n).mul_mem ((J n).inv_mem (generated n hx)) (generated n hg))
      rw [cube,Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ (mul_left_injective _),ih,pow_succ]
      omega
  have lengths (n) : (cube u n : Set G) ⊆ cayleyBall S (a*n^2) := by
    induction n with
    | zero => simp [cube,cayleyBall_zero]
    | succ n ih =>
      intro g hg
      rcases Finset.mem_union.mp hg with old|fresh
      · exact cayleyBall_monotone S (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.le_succ n) 2)) (ih old)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp fresh
        exact cayleyBall_monotone S (show a*n^2+a*(n+1)≤a*(n+1)^2 from by rw [←Nat.mul_add]; exact Nat.mul_le_mul_left a (by nlinarith))
          (mul_mem_cayleyBall S (ih hx) (radius n))
  obtain ⟨C,p,poly⟩ := growth
  obtain ⟨n,contr⟩ := break_polynomial C a p
  have cover : (cube u n : Set G) ⊆ cayleyBall S (a*n^2) ∩ (H:Set G) :=
    fun _ hx => ⟨lengths n hx,inH n (generated n hx)⟩
  have h := Set.ncard_le_ncard cover ((finite_cayleyBall sf _).inter_of_left _)
  rw [Set.ncard_coe_finset,count] at h
  exact contr.not_ge (h.trans (poly _))

#print axioms stationary
end WellNestedWordProblem.ShortChains
