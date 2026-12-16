import WellNestedWordProblem.MalnormalSpecialQuotients.InducedTreeFibers
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! A subgroup core in a tree gives visible cosets at each
vertex and edge. Passing from the subgroup action on the core
to the stabilizer action on visible cosets preserves finiteness
of the orbit bank. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
noncomputable section
variable {G X : Type} [Group G] [MulAction G X]
variable (H : Subgroup G) (B : Set X)

def coreCosetVisible (x : X) (c : G ⧸ H) : Prop :=
  (inducedRepresentative H c)⁻¹ • x ∈ B

variable (stable : ∀ (h : H) (x : X), h.val • x ∈ B ↔ x ∈ B)

include stable in
theorem core_coset_visibility_equivariant (g : G) (x : X) (c : G ⧸ H) :
    coreCosetVisible H B (g • x) (g • c) ↔ coreCosetVisible H B x c := by
  let h := inducedTransport H g c
  have eq : (inducedRepresentative H (g • c))⁻¹*g =
      h.val*(inducedRepresentative H c)⁻¹ := by
    change _ = ((inducedRepresentative H (g • c))⁻¹*g*inducedRepresentative H c)*
      (inducedRepresentative H c)⁻¹
    group
  unfold coreCosetVisible
  rw [←mul_smul,eq,mul_smul,stable]

include stable in
theorem core_coset_visibility_at_mk (g : G) (x : X) :
    coreCosetVisible H B x (QuotientGroup.mk g) ↔ g⁻¹ • x ∈ B := by
  let c : G ⧸ H := QuotientGroup.mk g
  let r := inducedRepresentative H c
  let h : H := ⟨r⁻¹*g, QuotientGroup.eq.mp (induced_representative_class H c)⟩
  have eq : r⁻¹ = h.val*g⁻¹ := by change _ = (r⁻¹*g)*g⁻¹; group
  unfold coreCosetVisible
  change r⁻¹ • x ∈ B ↔ g⁻¹ • x ∈ B
  rw [eq,mul_smul,stable]

abbrev CoreCosets (x : X) := {c : G ⧸ H // coreCosetVisible H B x c}

@[instance_reducible] def coreCosetAction (x : X) : MulAction (MulAction.stabilizer G x) (CoreCosets H B x) where
  smul g c := ⟨g.val • c.val, by
    have fixes : g.val • x = x := g.property
    have atX := (core_coset_visibility_equivariant H B stable g.val x c.val).mpr c.property
    rw [fixes] at atX
    exact atX⟩
  one_smul c := Subtype.ext (one_smul G c.val)
  mul_smul g h c := Subtype.ext (mul_smul g.val h.val c.val)

theorem visible_core_cosets_have_finite_orbit_bank (x : X) (bank : HasOrbitBank H B) :
    letI := coreCosetAction H B stable x
    HasOrbitBank (⊤ : Subgroup (MulAction.stabilizer G x)) (Set.univ : Set (CoreCosets H B x)) := by
  classical
  let _ := coreCosetAction H B stable x
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  let J := {i : I // ∃ g : G, g • u i = x}
  have belongs (i : I) : u i ∈ B := read ▸ ⟨i,1,one_smul H (u i)⟩
  let shift (i : J) : G := i.property.choose
  have hit (i : J) : shift i • u i = x := i.property.choose_spec
  let q (i : J) : CoreCosets H B x := ⟨QuotientGroup.mk (shift i),
    (core_coset_visibility_at_mk H B stable (shift i) x).mpr (by rw [←hit i,inv_smul_smul]; exact belongs i)⟩
  refine ⟨J,inferInstance,q,?_⟩
  apply Set.eq_univ_of_forall
  intro c
  obtain ⟨g,eq⟩ : ∃ g : G, QuotientGroup.mk g = c.val := Quotient.mk_surjective _
  have inside : g⁻¹ • x ∈ B := (core_coset_visibility_at_mk H B stable g x).mp (eq.symm ▸ c.property)
  obtain ⟨i,h,move⟩ := read.symm ▸ inside
  change h.val • u i = g⁻¹ • x at move
  have gi : (g*h.val) • u i = x := by rw [mul_smul,move,smul_inv_smul]
  let j : J := ⟨i,g*h.val,gi⟩
  let a : MulAction.stabilizer G x := ⟨(g*h.val)*(shift j)⁻¹,by
    change ((g*h.val)*(shift j)⁻¹) • x = x
    have down : (shift j)⁻¹ • x=u j :=
      (congrArg ((shift j)⁻¹ • ·) (hit j).symm).trans (inv_smul_smul ..)
    rw [mul_smul,down]
    exact gi⟩
  refine ⟨j,⟨a,Subgroup.mem_top a⟩,Subtype.ext ?_⟩
  change (QuotientGroup.mk (((g*h.val)*(shift j)⁻¹)*(shift j)) : G ⧸ H) = c.val
  rw [inv_mul_cancel_right,←eq]
  apply QuotientGroup.eq.mpr
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  exact H.inv_mem h.property

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.visible_core_cosets_have_finite_orbit_bank
