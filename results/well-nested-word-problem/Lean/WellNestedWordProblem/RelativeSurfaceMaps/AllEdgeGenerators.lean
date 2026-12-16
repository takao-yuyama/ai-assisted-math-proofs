import WellNestedWordProblem.RelativeSurfaceMaps.LocalPortEllipticity
import WNBassGeometricPorts

/-! Choose cyclic generators on all actual edges while keeping the
chosen generators on the representatives used in the port charts. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a)

theorem all_edge_generators (tf : ∀ x : G, IsOfFinOrder x → x = 1) :
    ∃ z : ∀ e : Edge t, Rim (a := a) e,
      (∀ q, z (representative A.domain q) = A.gen q) ∧
      (∀ e (u : Rim (a := a) e), ∃ n : ℤ, z e ^ n = u) ∧
      ∀ e, ¬ IsOfFinOrder (z e : G) := by
  classical
  have bases (e : Edge t) : ∃ x : Rim (a := a) e, ∀ y : Rim (a := a) e, ∃ n : ℤ, x ^ n = y := by
    obtain ⟨f⟩ := atlas_edge_cyclic A tf e
    let _ : IsCyclic (Rim (a := a) e) := isCyclic_of_surjective f.toMonoidHom f.surjective
    obtain ⟨x,eq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (Rim (a := a) e))
    exact ⟨x,fun y => Subgroup.mem_zpowers_iff.mp (by rw [eq]; trivial)⟩
  choose r r_span using bases
  let e₀ (e : Edge t) := representative A.domain (orbitEdge a e)
  let iso {e f : Edge t} (h : e = f) : Rim (a := a) e ≃* Rim (a := a) f :=
    MulEquiv.subgroupCongr (congrArg (fun x : Edge t => Rim (a := a) x) h)
  let z (e : Edge t) : Rim (a := a) e := if h : e₀ e = e then
    iso h (A.gen (orbitEdge a e)) else r e
  have spans (e : Edge t) (u : Rim (a := a) e) : ∃ n : ℤ, z e ^ n = u := by
    by_cases h : e₀ e = e
    · obtain ⟨n,eq⟩ := A.spans (orbitEdge a e) ((iso h).symm u)
      refine ⟨n,?_⟩
      change (if k : e₀ e = e then iso k (A.gen (orbitEdge a e)) else r e) ^ n = u
      rw [dite_eq_left h,← map_zpow,eq,MulEquiv.apply_symm_apply]
    · simpa only [z,dite_eq_right h] using r_span e u
  refine ⟨z,?_,spans,?_⟩
  · intro q
    let e := representative A.domain q
    have h : e₀ e = e := by change representative A.domain (orbitEdge a e) = e; simp only [e,represents]
    have value {e f : Edge t} (eq : e = f) (x : Rim (a := a) e) :
        (iso eq x : G) = (x : G) := by subst f; rfl
    change (if k : e₀ e = e then iso k (A.gen (orbitEdge a e)) else r e) = A.gen q
    rw [dite_eq_left h]
    apply Subtype.ext
    rw [value h (A.gen (orbitEdge a e))]
    change (A.gen (orbitEdge a (representative A.domain q)) : G) = _
    rw [represents]
  · intro e finite
    have unit : z e = 1 := Subtype.ext (tf _ finite)
    obtain ⟨f⟩ := atlas_edge_cyclic A tf e
    obtain ⟨n,eq⟩ := spans e (f (Multiplicative.ofAdd 1))
    rw [unit,one_zpow] at eq
    exact (by decide : (1 : ℤ) ≠ 0) (f.injective (eq.symm.trans f.map_one.symm))

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.all_edge_generators
