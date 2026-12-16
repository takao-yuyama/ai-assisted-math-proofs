import WNSubgroupProductGrowth

/-! Relative growth of a kernel and growth in its quotient bound the
growth of the group. The kernel need not be finitely generated. -/
namespace WellNestedWordProblem.ExtensionGrowth
open PolynomialGrowth WellNestedWordProblem.LocalGrowth WNPlane
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G Q T : Type} [Group G] [Group Q]

private theorem map_ball (f : G→*Q) (S : Set G) (r : ℕ) {x : G} (hx : x∈cayleyBall S r) :
    f x∈cayleyBall (f '' S) r := by
  obtain ⟨l,len,gen,rfl⟩ := hx
  refine ⟨l.map f,by simpa using len,?_,(map_list_prod f l).symm⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (gen a ha).imp (Set.mem_image_of_mem f) (fun h => by simpa using Set.mem_image_of_mem f h)

theorem fiber_bound (f : G→*Q) (S : Set G) (sf : S.Finite) (r : ℕ) :
    growthFunction S r ≤ growthFunction (f '' S) r *
      (cayleyBall S (r+r) ∩ (f.ker : Set G)).ncard := by
  classical
  let B := cayleyBall S r
  let rep (q : Q) := if h : ∃ g∈B,f g=q then h.choose else 1
  have spec (x : G) (hx : x∈B) : rep (f x)∈B ∧ f (rep (f x))=f x := by
    have e : ∃ g∈B,f g=f x := ⟨x,hx,rfl⟩
    simp only [rep,dite_eq_left e]
    exact e.choose_spec
  let encode (x : G) : Q×G := (f x,(rep (f x))⁻¹*x)
  change B.ncard ≤ (cayleyBall (f '' S) r).ncard*_
  rw [←Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn encode (ht := (finite_cayleyBall (sf.image f) r).prod ((finite_cayleyBall sf _).inter_of_left _))
  · intro x hx
    obtain ⟨inB,image⟩ := spec x hx
    exact ⟨map_ball f S r hx,mul_mem_cayleyBall S (inv_mem_cayleyBall S inB) hx,
      by change f ((rep (f x))⁻¹*x)=1; simp [image]⟩
  · intro x hx y hy eq
    have first : f x=f y := congrArg Prod.fst eq
    have second : (rep (f x))⁻¹*x=(rep (f y))⁻¹*y := congrArg Prod.snd eq
    rw [first] at second
    exact mul_left_cancel second

theorem growth [DecidableEq G] {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (f : G→*Q) (kernel : LocallyPolynomial f.ker) (quotient : HasPolynomialGrowth Q) :
    HasPolynomialGrowth G := by
  obtain ⟨S,gen,sf⟩ := Group.fg_iff.mp (fg_of_marking m)
  obtain ⟨C,d,relative⟩ := relative_of_local m wp sf kernel
  obtain ⟨e,hq⟩ := OMA.exists_growth_degree quotient
  obtain ⟨a,ha,qbound⟩ := hq (f '' S) (sf.image f)
  refine ⟨S,sf,gen,a*((C:ℝ)+1)*3^d,e+d,by positivity,?_⟩
  intro n hn
  have step := (fiber_bound f S sf n).trans (Nat.mul_le_mul_left _ (relative (n+n)))
  have scale : n+n+1≤3*n := by omega
  have upper := step.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_left scale d)))
  have realBound : (growthFunction S n:ℝ) ≤ (growthFunction (f '' S) n:ℝ)*((C:ℝ)+1)*(3*(n:ℝ))^d := by
    rw [mul_assoc]
    exact_mod_cast upper
  calc
    (growthFunction S n:ℝ) ≤ _ := realBound
    _ ≤ (a*(n:ℝ)^e)*((C:ℝ)+1)*(3*(n:ℝ))^d := by gcongr; exact qbound n hn
    _ = _ := by rw [mul_pow,pow_add]; ring

#print axioms growth
end WellNestedWordProblem.ExtensionGrowth
