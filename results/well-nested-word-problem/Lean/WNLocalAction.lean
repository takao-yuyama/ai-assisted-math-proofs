import WNConjugateOrbits
import WNPlaneNormalPower

/-! Each element normalizing a locally finite subgroup acts on the entire
subgroup with finite order, even when this subgroup has no finite
generating set. -/
namespace WellNestedWordProblem.ConjugateOrbits
open WNPlane
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] projectInstance
variable {G T : Type} [Group G]

private theorem periodic_in_finite (h t : G) (J : Subgroup G) [Finite J]
    (hn : h∈Subgroup.normalizer (J:Set G)) (ht : t∈J) : ∃ n : Nat, 0<n ∧ Commute (h^n) t := by
  let f (n : Nat) : J := ⟨h^n*t*(h^n)⁻¹,
    (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (J:Set G)).pow_mem hn n) t).mp ht⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have witness {i j : Nat} (lt : i<j) (eq : f i=f j) : ∃n : Nat,0<n ∧ Commute (h^n) t := by
    obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le lt.le
    have pos : 0<n := by omega
    refine ⟨n,pos,?_⟩
    have same := congrArg Subtype.val eq
    change h^i*t*(h^i)⁻¹=h^j*t*(h^j)⁻¹ at same
    rw [he,pow_add,mul_inv_rev] at same
    have middle := congrArg (fun y => (h^i)⁻¹*y*h^i) same
    have fix : t=h^n*t*(h^n)⁻¹ := by simpa [mul_assoc] using middle
    change h^n*t=t*h^n
    simpa [mul_assoc] using (congrArg (·*h^n) fix).symm
  rcases lt_or_gt_of_ne ne with small|large
  · exact witness small eq
  · exact witness large eq.symm

/-- Every single action element has one common period on all of H. -/
theorem action_power {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (H : Subgroup G)
    (loc : ∀ J : Subgroup G, J≤H → J.FG → Finite J)
    (h : G) (normalizes : h∈Subgroup.normalizer (H:Set G)) :
    ∃ M : Nat, 0<M ∧ ∀ t∈H,Commute (h^M) t := by
  classical
  by_cases finite : IsOfFinOrder h
  · obtain ⟨M,pos,triv⟩ := finite.exists_pow_eq_one
    exact ⟨M,pos,fun t _ => triv ▸ Commute.one_left t⟩
  obtain ⟨M,pos,all⟩ := PowerCoding.uniform_conjugate_power m wp h h finite
  refine ⟨M,pos,?_⟩
  intro t ht
  obtain ⟨J,fin,_,inc,act⟩ := finite_invariant m wp (Set.finite_singleton h) (Set.finite_singleton t)
    H (Set.singleton_subset_iff.mpr normalizes) (Set.singleton_subset_iff.mpr ht) loc
  have hn := act (Subgroup.subset_closure (Set.mem_singleton h))
  obtain ⟨n,good,comm⟩ := periodic_in_finite h t J hn (inc (Set.mem_singleton t))
  have fixed := all t ⟨n,good,by
    change h^n=t*h^n*t⁻¹
    rw [←comm.eq,mul_inv_cancel_right]⟩
  change h^M*t=t*h^M
  exact (congrArg (·*t) fixed).trans (by simp [MulAut.conj_apply,mul_assoc])

#print axioms action_power
end WellNestedWordProblem.ConjugateOrbits
