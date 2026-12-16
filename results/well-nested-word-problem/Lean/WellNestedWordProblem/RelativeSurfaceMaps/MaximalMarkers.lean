import WellNestedWordProblem.RelativeSurfaceMaps.CentralizerNormalizer
import WellNestedWordProblem.RelativeSurfaceMaps.RelativePowerInvariance

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open scoped Pointwise
open WellNestedWordProblem.GraphPair.Whitehead
variable {G : Type} [Group G] [IsMulTorsionFree G]
variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))

include cyclic in
private theorem generator_actual (x : G) (live : x ≠ 1) :
    ∃ (s : G) (n : ℤ), s ≠ 1 ∧ n ≠ 0 ∧ x = s^n ∧
      Subgroup.centralizer ({s} : Set G) = Subgroup.zpowers s ∧ direction s = direction x := by
  let C := Subgroup.centralizer ({x} : Set G)
  obtain ⟨s,span⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp (cyclic x live)
  have member : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  obtain ⟨n,power⟩ := Subgroup.mem_zpowers_iff.mp (span ▸ member)
  have sLive : s ≠ 1 := by intro e; exact live (by simpa only [e,one_zpow] using power.symm)
  have nLive : n ≠ 0 := by intro e; exact live (by simpa only [e,zpow_zero] using power.symm)
  have eq : Subgroup.centralizer ({s} : Set G) = C := by
    change Subgroup.centralizer ({s} : Set G) = Subgroup.centralizer ({x} : Set G)
    rw [←power,powers_same_centralizer cyclic sLive nLive]
  exact ⟨s,n,sLive,nLive,power.symm,eq.trans span.symm,congrArg Quotient.mk'' eq⟩

include cyclic in
/-- Replace a finite list of nonidentity elements by one generator
per conjugacy class of maximal cyclic subgroups. Every old element
is a conjugate of a nonzero power of its representative. Every
representative comes from one of the original elements. -/
theorem maximal_markers {I : Type} [Fintype I] (u : I → G) (live : ∀ i, u i ≠ 1) :
    ∃ (J : Type) (_ : Fintype J) (s : J → G),
      (∀ j, s j ≠ 1) ∧
      (∀ j, Subgroup.centralizer ({s j} : Set G) = Subgroup.zpowers (s j)) ∧
      Function.Injective (fun j => direction (s j)) ∧
      (∀ i, ∃ (j : J) (g : G) (n : ℤ), n ≠ 0 ∧ u i = (MulAut.conj g) ((s j)^n)) ∧
      ∀ j, ∃ (i : I) (n : ℤ), n ≠ 0 ∧ u i = (s j)^n := by
  classical
  let support : Finset (Class G) := Finset.univ.image (fun i => direction (u i))
  let J := {q : Class G // q ∈ support}
  let _ : Fintype J := Finset.fintypeCoeSort support
  have picks (j : J) : ∃ i, direction (u i) = j.val := by
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp j.property
    exact ⟨i,eq⟩
  choose i orig using picks
  have data (j : J) := generator_actual cyclic (u (i j)) (live (i j))
  choose s n next nz eq span dir using data
  have index (j : J) : direction (s j) = j.val := (dir j).trans (orig j)
  refine ⟨J,inferInstance,s,next,span,fun j k same => Subtype.ext
    ((index j).symm.trans (same.trans (index k))),?_,fun j => ⟨i j,n j,nz j,eq j⟩⟩
  intro i'
  let j : J := ⟨direction (u i'),Finset.mem_image.mpr ⟨i',Finset.mem_univ _,rfl⟩⟩
  have equiv : direction (u i') = direction (s j) := (index j).symm
  obtain ⟨g,turn⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact equiv))
  have old : u i' ∈ g • Subgroup.centralizer ({s j} : Set G) :=
    turn.symm ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl
  obtain ⟨x,hx,hits⟩ := (Subgroup.mem_smul_pointwise_iff_exists ..).mp old
  obtain ⟨p,hp⟩ := Subgroup.mem_zpowers_iff.mp (span j ▸ hx)
  refine ⟨j,ConjAct.ofConjAct g,p,?_,?_⟩
  · intro zero
    apply live i'
    have one : x = 1 := by simpa only [zero,zpow_zero] using hp.symm
    rw [←hits,one]
    exact map_one (MulAut.conj (ConjAct.ofConjAct g))
  · rw [hp]
    exact hits.symm

/-- Changing the index set when removing redundant peripheral
conjugacy classes preserves relative free indecomposability. -/
theorem split_iff_maximal_markers {I J B : Type} [DecidableEq B]
    (basis : G ≃* FreeGroup B) (nonabelian : ¬ IsMulCommutative G)
    (u : I → G) (s : J → G) (live : ∀ j, s j ≠ 1)
    (covered : ∀ i, ∃ (j : J) (g : G) (n : ℤ), n ≠ 0 ∧ u i = (MulAut.conj g) ((s j)^n))
    (realized : ∀ j, ∃ (i : I) (n : ℤ), n ≠ 0 ∧ u i = (s j)^n) :
    HasFreeSplitting (fun i => (basis (u i)).toWord) ↔ HasFreeSplitting (fun j => (basis (s j)).toWord) := by
  open WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree in
  rw [graph_pair_splitting_iff basis u nonabelian,graph_pair_splitting_iff basis s nonabelian]
  have inf (j : J) : ¬ IsOfFinOrder (s j) := fun h => live j ((isOfFinOrder_iff_eq_one _).mp h)
  constructor
  · rintro ⟨V,t,a,no,moves,free,fix⟩
    refine ⟨V,t,a,no,moves,free,fun j => ?_⟩
    obtain ⟨i,n,nz,eq⟩ := realized j
    apply (WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.fixed_conjugate_power_iff a free (inf j) n nz 1).mp
    simpa only [inv_one,one_mul,mul_one,←eq] using fix i
  · rintro ⟨V,t,a,no,moves,free,fix⟩
    refine ⟨V,t,a,no,moves,free,fun i => ?_⟩
    obtain ⟨j,g,n,nz,eq⟩ := covered i
    rw [eq]
    exact (WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.fixed_conjugate_power_iff a free (inf j) n nz g).mpr (fix j)

#print axioms maximal_markers
#print axioms split_iff_maximal_markers
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
