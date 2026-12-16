import WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
import Mathlib.Data.Int.Basic

/-! In the free-group setting the stabilizer of a maximal cyclic
subgroup under conjugation is the cyclic subgroup itself. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections

variable {G : Type} [Group G]

variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
variable (tf : ∀ x : G, IsOfFinOrder x → x = 1)

include cyclic tf in
private theorem no_conjugate_inverse {x : G} (live : x ≠ 1) (g : G) :
    (MulAut.conj g) x ≠ x⁻¹ := by
  intro flip
  have square_ne {y : G} (hy : y ≠ 1) : y ^ (2 : ℕ) ≠ 1 := fun eq =>
    hy (tf y (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,eq⟩))
  have other : x⁻¹ ≠ x := by
    intro eq
    apply square_ne live
    rw [pow_two]
    exact (congrArg (fun y : G => y * x) eq.symm).trans (inv_mul_cancel x)
  have liveG : g ≠ 1 := by
    intro eq
    apply other
    simpa [eq] using flip.symm
  have parity : (g ^ (2 : ℕ)) * x * (g ^ (2 : ℕ))⁻¹ = x := by
    calc
      _ = (MulAut.conj g) ((MulAut.conj g) x) := by
        simp only [pow_two,MulAut.conj_apply]
        group
      _ = x := by rw [flip,map_inv,flip,inv_inv]
  let H := Subgroup.centralizer ({g ^ (2 : ℕ)} : Set G)
  have hX : x ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr
    (mul_inv_eq_iff_eq_mul.mp parity).symm
  have hG : g ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl g).pow_right 2)
  let _ : IsCyclic H := cyclic _ (square_ne liveG)
  let _ : CommGroup H := IsCyclic.commGroup
  have same : g * x = x * g := congrArg Subtype.val (mul_comm (⟨g,hG⟩ : H) ⟨x,hX⟩)
  exact other (flip.symm.trans (by rw [MulAut.conj_apply,same,mul_inv_cancel_right]))

include cyclic tf in
/-- A conjugation preserving the centralizer of a nontrivial element
is conjugation by an element of that centralizer. -/
theorem mem_of_normalizes_centralizer {x : G} (live : x ≠ 1) (g : G)
    (h : (Subgroup.centralizer ({x} : Set G)).map (MulAut.conj g).toMonoidHom =
      Subgroup.centralizer ({x} : Set G)) :
    g ∈ Subgroup.centralizer ({x} : Set G) := by
  let C := Subgroup.centralizer ({x} : Set G)
  let f := (MulAut.conj g).toMonoidHom
  obtain ⟨c,span⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp (cyclic x live)
  have belongs : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have cLive : c ≠ 1 := by
    intro eq
    rw [eq,Subgroup.zpowers_one_eq_bot] at span
    exact live (Subgroup.mem_bot.mp (span ▸ belongs))
  have cMem : c ∈ C := span ▸ Subgroup.mem_zpowers c
  change C.map f = C at h
  have forward : f c ∈ C := h ▸ Subgroup.mem_map.mpr ⟨c,cMem,rfl⟩
  have backward : c ∈ C.map f := h.symm ▸ cMem
  obtain ⟨y,hy,reads⟩ := Subgroup.mem_map.mp backward
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (span ▸ forward)
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (span ▸ hy)
  have exp : c ^ (n * m) = c := by rw [zpow_mul,hn,←map_zpow,hm,reads]
  have nMul : n * m = 1 := injective_zpow_iff_not_isOfFinOrder.mpr (fun q => cLive (tf c q))
    (by simpa only [zpow_one] using exp)
  have nAbs : n.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right (n := m.natAbs) (by
    simpa only [Int.natAbs_mul,Int.natAbs_one] using congrArg Int.natAbs nMul)
  have values : n = 1 ∨ n = -1 := by omega
  have fixed : f c = c := by
    rcases values with pos | neg
    · rw [pos,zpow_one] at hn
      exact hn.symm
    · rw [neg,zpow_neg_one] at hn
      exact (no_conjugate_inverse cyclic tf cLive g hn.symm).elim
  have same : C = Subgroup.centralizer ({c} : Set G) :=
    same_centralizer cyclic live cLive (Subgroup.mem_centralizer_singleton_iff.mp cMem).symm
  change g ∈ C
  rw [same]
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  change g * c * g⁻¹ = c at fixed
  exact mul_inv_eq_iff_eq_mul.mp fixed

#print axioms mem_of_normalizes_centralizer
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
