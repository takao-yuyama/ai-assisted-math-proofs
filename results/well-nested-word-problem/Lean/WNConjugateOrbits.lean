import WNShortChains
import WNSubgroupProductGrowth

/-! Finite subsets of a locally finite subgroup are contained in a finite
subgroup invariant under any prescribed finitely generated normalizing
group, whenever the ambient word problem is well-nested MCFL. -/
namespace WellNestedWordProblem.ConjugateOrbits
open WNPlane WellNestedWordProblem.LocalGrowth WellNestedWordProblem.ShortChains PolynomialGrowth
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] projectInstance
variable {G T : Type} [Group G]

private def conjugates (S A : Set G) (n : Nat) :=
  Set.image2 (fun g x : G => g*x*g⁻¹) (cayleyBall S n) A

private theorem ball_closure (S : Set G) (n : Nat) : cayleyBall S n ⊆ Subgroup.closure S := by
  rintro x ⟨l,_,all,rfl⟩
  apply Subgroup.list_prod_mem
  intro y hy
  rcases all y hy with pos|neg
  · exact Subgroup.subset_closure pos
  · simpa using (Subgroup.closure S).inv_mem (Subgroup.subset_closure neg)

theorem invariant_fg {S A : Set G} (sf : S.Finite) (af : A.Finite) (H : Subgroup G)
    (action : S ⊆ Subgroup.normalizer (H:Set G)) (inside : A ⊆ H)
    (growth : RelativePolynomial (S∪A) H) :
    ∃ J : Subgroup G, J.FG ∧ J≤H ∧ A⊆J ∧ Subgroup.closure S ≤ Subgroup.normalizer (J:Set G) := by
  classical
  let P (n : Nat) := conjugates S A n
  let J (n : Nat) := Subgroup.closure (P n)
  have step (n : Nat) : J n ≤ J (n+1) := by
    apply Subgroup.closure_mono
    rintro _ ⟨g,hg,x,hx,rfl⟩
    exact ⟨g,cayleyBall_monotone _ (Nat.le_succ n) hg,x,hx,rfl⟩
  have sub (n : Nat) : J n ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,hg,x,hx,rfl⟩
    have normalizes := (Subgroup.closure_le _).mpr action (ball_closure S n hg)
    exact (Subgroup.mem_normalizer_iff.mp normalizes x).mp (inside hx)
  have ball (n : Nat) : cayleyBall S n ⊆ cayleyBall (S∪A) n := by
    rintro _ ⟨l,hl,g,rfl⟩
    exact ⟨l,hl,fun x hx => (g x hx).imp Or.inl Or.inl,rfl⟩
  have short (n : Nat) (ne : J n≠J (n+1)) : ∃ u∈J (n+1),u∉J n ∧ u∈cayleyBall (S∪A) (3*(n+1)) := by
    have fail : ¬ P (n+1) ⊆ J n := by
      intro h
      exact ne (le_antisymm (step n) ((Subgroup.closure_le _).mpr h))
    obtain ⟨u,hu,notmem⟩ := Set.not_subset.mp fail
    refine ⟨u,Subgroup.subset_closure hu,notmem,?_⟩
    obtain ⟨g,good,t,ht,rfl⟩ := hu
    have hg := ball _ good
    have gen : t∈cayleyBall (S∪A) 1 := mem_cayleyBall_one_of_mem (Or.inr ht)
    exact cayleyBall_monotone _ (by omega : (n+1+1)+(n+1) ≤ 3*(n+1))
      (mul_mem_cayleyBall _ (mul_mem_cayleyBall _ hg gen) (inv_mem_cayleyBall _ hg))
  obtain ⟨n,fix⟩ := stationary (sf.union af) H growth J step sub 3 short
  have finite : (P n).Finite := (finite_cayleyBall sf n).image2 _ af
  have fg : (J n).FG := ⟨finite.toFinset,by simp [J]⟩
  have inJ : A⊆J n := by
    intro x hx
    apply Subgroup.subset_closure
    exact ⟨1,one_mem_cayleyBall _ _,x,hx,by simp⟩
  have carry {g : G} (hg : g∈cayleyBall S 1) (x : G) (hx : x∈J n) : g*x*g⁻¹∈J n := by
    rw [fix]
    let f : G →* G := (MulAut.conj g).toMonoidHom
    have inc : J n ≤ (J (n+1)).comap f := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨w,hw,t,ht,rfl⟩
      change g*(w*t*w⁻¹)*g⁻¹∈J (n+1)
      apply Subgroup.subset_closure
      refine ⟨g*w,?_,t,ht,by simp [mul_assoc]⟩
      simpa [Nat.add_comm] using mul_mem_cayleyBall S hg hw
    exact inc hx
  refine ⟨J n,fg,sub n,inJ,(Subgroup.closure_le _).mpr ?_⟩
  intro s hs
  have gen := mem_cayleyBall_one_of_mem hs
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨carry gen _,fun h => ?_⟩
  simpa [mul_assoc] using carry (inv_mem_cayleyBall S gen) _ h

theorem finite_invariant {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    {S A : Set G} (sf : S.Finite) (af : A.Finite) (H : Subgroup G)
    (action : S ⊆ Subgroup.normalizer (H:Set G)) (inside : A ⊆ H)
    (loc : ∀ J : Subgroup G, J≤H → J.FG → Finite J) :
    ∃ J : Subgroup G, Finite J ∧ J≤H ∧ A⊆J ∧ Subgroup.closure S ≤ Subgroup.normalizer (J:Set G) := by
  classical
  have relative := relative_of_local m wp (sf.union af) (locally_polynomial_of_locally_finite H loc)
  obtain ⟨J,fg,sub,inc,normal⟩ := invariant_fg sf af H action inside relative
  exact ⟨J,loc J sub fg,sub,inc,normal⟩

#print axioms finite_invariant
end WellNestedWordProblem.ConjugateOrbits
