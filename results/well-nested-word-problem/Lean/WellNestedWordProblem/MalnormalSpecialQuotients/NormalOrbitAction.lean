import WellNestedWordProblem.MalnormalSpecialQuotients.LocalOrbits
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! An ambient action descends to the orbits of a normal
subgroup. This applies both to finite special wall quotients
and to the actual filled orbit graph. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {G V : Type} [Group G] [MulAction G V] (N : Subgroup G) [N.Normal]

@[instance_reducible] def normalOrbitAction : MulAction G (Orbit N V) where
  smul g := Quotient.map (g • ·) (by
    rintro x y ⟨k,eq⟩
    let h : N := ⟨g*k.val*g⁻¹,(inferInstance : N.Normal).conj_mem k.val k.property g⟩
    refine ⟨h,?_⟩
    change (g*k.val*g⁻¹) • (g • y)=g • x
    change k.val • y=x at eq
    rw [mul_smul,mul_smul,inv_smul_smul,eq])
  one_smul q := by
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective q
    exact congrArg (point N) (one_smul G v)
  mul_smul g h q := by
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective q
    exact congrArg (point N) (mul_smul g h v)

theorem normal_orbit_action_at_point (g : G) (v : V) :
    (normalOrbitAction N).smul g (point N v)=point N (g • v) := rfl

theorem normal_subgroup_trivial_on_its_orbits (k : N) (q : Orbit N V) :
    (normalOrbitAction N).smul k.val q=q := by
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective q
  exact orbit_move k v

@[instance_reducible] def normalOrbitQuotientAction : MulAction (G⧸N) (Orbit N V) := by
  let _ := normalOrbitAction (V:=V) N
  let ρ := MulAction.toPermHom G (Orbit N V)
  have kills : N≤ρ.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro q
    exact normal_subgroup_trivial_on_its_orbits N ⟨g,hg⟩ q
  exact MulAction.compHom (Orbit N V) (QuotientGroup.lift N ρ kills)

theorem normal_orbit_quotient_action_at_point (g : G) (v : V) :
    (normalOrbitQuotientAction N).smul (QuotientGroup.mk g) (point N v)=point N (g • v) := rfl

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.normal_orbit_quotient_action_at_point
