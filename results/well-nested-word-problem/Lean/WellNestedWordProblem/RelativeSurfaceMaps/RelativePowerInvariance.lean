import WellNestedWordProblem.RelativeSurfaceMaps.AlgebraicFreeSplitting
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalCenters

namespace WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {G U : Type} [Group G] {r : Rooted U} (A : Action G U r)

/-- In a tree action with trivial edge stabilizers, a nontrivial
power with a fixed vertex forces its root to fix the same vertex. -/
theorem fixed_root_of_power (free : ∀ e : Edge r, Subsingleton (Rim (a := A) e))
    (g : G) (n : ℤ) (nontrivial : g^n ≠ 1) {v : U} (at_ : A.act (g^n) v = v) :
    A.act g v = v := by
  by_contra diff
  have commute : g^n * g = g * g^n := (Commute.refl g).zpow_left n
  have pair : A.act (g^n) (A.act g v) = A.act g v := by
    rw [←act_mul,commute,act_mul,at_]
  obtain ⟨u,ed,fixed,_⟩ := Cylinders.fixed_next A (g^n) diff pair at_
  let s : Rim (a := A) ⟨A.act g v,u,ed⟩ := ⟨g^n,pair,fixed⟩
  let _ := free ⟨A.act g v,u,ed⟩
  have eq : s = 1 := Subsingleton.elim _ _
  exact nontrivial (congrArg (fun h : Rim (a := A) ⟨A.act g v,u,ed⟩ => (h : G)) eq)

theorem fixed_conjugate_power_iff
    (free : ∀ e : Edge r, Subsingleton (Rim (a := A) e))
    {g : G} (infinite : ¬ IsOfFinOrder g) (n : ℤ) (nz : n ≠ 0) (k : G) :
    (∃ v, A.act (k * g^n * k⁻¹) v = v) ↔ ∃ v, A.act g v = v := by
  constructor
  · rintro ⟨v,at_⟩
    have under := Cylinders.conjugate_fixes (a := A) k⁻¹ at_
    have eq : (MulAut.conj k⁻¹) (k * g^n * k⁻¹) = g^n := by
      simp only [MulAut.conj_apply]
      group
    change A.act ((MulAut.conj k⁻¹) (k * g^n * k⁻¹)) _ = _ at under
    rw [eq] at under
    exact ⟨_,fixed_root_of_power A free g n
      (fun h => infinite (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n,nz,h⟩)) under⟩
  · rintro ⟨v,fixed⟩
    have power : g^n ∈ Fix A v := (Fix A v).zpow_mem fixed n
    exact ⟨A.act k v,Cylinders.conjugate_fixes (a := A) k power⟩

/-- Relative free splittings depend on the conjugacy and nonzero-power
classes of the nonidentity marked elements in a torsion-free group. -/
theorem relative_split_power_iff {B I : Type} [DecidableEq B]
    (φ : G ≃* FreeGroup B) (nonabelian : ¬ IsMulCommutative G)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (z w : I → G) (non : ∀ i, z i ≠ 1)
    (rel : ∀ i, ∃ (k : G) (n : ℤ), n ≠ 0 ∧ w i = k * (z i)^n * k⁻¹) :
    HasFreeSplitting (fun i => (φ (z i)).toWord) ↔ HasFreeSplitting (fun i => (φ (w i)).toWord) := by
  rw [graph_pair_splitting_iff φ z nonabelian,graph_pair_splitting_iff φ w nonabelian]
  have fixed {V : Type} {t : Rooted V} (a : Action G V t)
      (free : ∀ e : Edge t, Subsingleton (Rim (a := a) e)) (i : I) :
      (∃ v, a.act (w i) v = v) ↔ (∃ v, a.act (z i) v = v) := by
    obtain ⟨k,n,nz,eq⟩ := rel i
    rw [eq]
    exact fixed_conjugate_power_iff a free (fun h => non i (tf _ h)) n nz k
  constructor
  · rintro ⟨V,t,a,no,moves,free,here⟩
    exact ⟨V,t,a,no,moves,free,fun i => (fixed a free i).mpr (here i)⟩
  · rintro ⟨V,t,a,no,moves,free,here⟩
    exact ⟨V,t,a,no,moves,free,fun i => (fixed a free i).mp (here i)⟩

#print axioms relative_split_power_iff
#print axioms fixed_root_of_power
end WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
