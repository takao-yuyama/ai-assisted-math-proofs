import WellNestedWordProblem.CubicalGeometry.PolygonCharges

/-! A polygon may carry any finite family of integer-valued, 1-Lipschitz
potentials. Its total signed charge admits a uniform bound for each fixed
number of sides. The bound is independent of the chosen functions. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

structure Potentials (m : Marking ev) (P : I → Subgroup G) where
  active : Finset (Coset P)
  value : Coset P → G → ℤ
  lipschitz : ∀u∈active, ∀x y, value u x-value u y≤(wordDistance m).d x y

namespace Potentials
noncomputable def score (v : Potentials m P) (s : List (TaggedArc m P)) : ℤ :=
  ∑ u ∈ v.active, Charges u (v.value u) s

def covers (v : Potentials m P) (s : List (TaggedArc m P)) : Prop :=
  ∀ u∈v.active, ∀a∈s, Whole u a

@[simp] theorem score_append (v : Potentials m P) (a b : List (TaggedArc m P)) :
    v.score (a++b)=v.score a+v.score b := by simp [score,Finset.sum_add_distrib]

theorem bounded [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i)
    (n : Nat) : ∃ M : Nat, ∀ (v : Potentials m P) (s : List (TaggedArc m P)) (x : G),
    Chain x x s → v.covers s → s.length≤n → v.score s ≤ M := by
  classical
  obtain ⟨B,bypass⟩ := isolated_side C Q hyp qc am n
  refine ⟨n*((n+1)*B),?_⟩
  intro v s x loop_ covers cap
  let tags := (s.filterMap (fun a => a.tag 0)).toFinset
  let seen := v.active ∩ tags
  have sub : seen⊆v.active := Finset.inter_subset_left
  have trunc : ∑u∈seen, Charges u (v.value u) s = v.score s := by
    apply Finset.sum_subset sub
    intro u hu absent
    apply List.sum_eq_zero
    intro z mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    have notag : a.tag 0≠some u := fun hit => absent (Finset.mem_inter.mpr ⟨hu,List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨a,ha,hit⟩)⟩)
    simp [charge,notag]
  rw [←trunc]
  have bound (u) (hu : u∈seen) := cycle_charge_bound u (v.value u) (v.lipschitz u (sub hu)) n B (bypass u)
    s x loop_ (covers u (sub hu)) cap
  have total := Finset.sum_le_sum bound
  have count : seen.card ≤ n := calc
    seen.card ≤ tags.card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ (s.filterMap (fun a => a.tag 0)).length := List.toFinset_card_le _
    _ ≤ s.length := List.length_filterMap_le _ _
    _ ≤ n := cap
  have num : (seen.card:ℤ) ≤ n := by exact_mod_cast count
  have small := mul_le_mul_of_nonneg_right num (Int.natCast_nonneg ((n+1)*B))
  simpa [nsmul_eq_mul] using total.trans (by simpa [nsmul_eq_mul] using small)

end Potentials
#print axioms Potentials.bounded
end WellNestedWordProblem.CubicalGeometry.Depth
