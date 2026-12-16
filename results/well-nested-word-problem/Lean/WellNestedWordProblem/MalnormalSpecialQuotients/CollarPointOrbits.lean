import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteMetricOrbitBanks
import WellNestedWordProblem.CubicalGeometry.TaggedCosets
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedOuterCollarActions

/-! A finite family of base collars with bounded distance to
peripheral orbits has finitely many collar-point orbits. Finite
frame factors may contribute finitely many centres to each collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {G I V Q : Type} [Group G] [MulAction G V] [MulAction G I]

abbrev CollarPoints (C : I → Set V) := (i : I)×C i

variable {C : I → Set V}
variable (move : ∀ (g : G) i x,x∈C i → g • x∈C (g • i))

@[instance_reducible] def collarPointAction : MulAction G (CollarPoints C) where
  smul g p := ⟨g • p.1,⟨g • p.2.val,move g p.1 p.2.val p.2.property⟩⟩
  one_smul p := by
    apply Sigma.ext (one_smul G p.1)
    have same : ∀ v,v∈C ((1 : G) • p.1) ↔ v∈C p.1 := by simp
    exact (Subtype.heq_iff_coe_eq same).mpr (one_smul G p.2.val)
  mul_smul g h p := by
    apply Sigma.ext (mul_smul g h p.1)
    have same : ∀ v,v∈C ((g*h) • p.1) ↔ v∈C (g • h • p.1) := by rw [mul_smul]; exact fun _=>Iff.rfl
    exact (Subtype.heq_iff_coe_eq same).mpr (mul_smul g h p.2.val)

variable [Finite I] [Finite Q]

theorem finite_collar_point_orbits_from_base_centers (P : I → Subgroup G)
    (C : Coset P → Set V) (move : ∀ (g : G) i x,x∈C i → g • x∈C (g • i))
    (D : Distance V)
    (iso : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x r,{y | D.d y x≤r}.Finite)
    (centre : I → Q → V)
    (close : ∀ i,∃ r,∀ x∈C (representative P i 1),
      ∃ g∈P i,∃ q : Q,D.d x (g • centre i q)≤r) :
    letI := collarPointAction move
    Finite (Orbit G (CollarPoints C)) := by
  let _ := collarPointAction move
  choose r bound using close
  let Base (i : I) (q : Q) := {y : V // y∈C (representative P i 1) ∧ D.d y (centre i q)≤r i}
  let _ (i : I) (q : Q) : Finite (Base i q) :=
    (proper (centre i q) (r i)).subset (fun y hy=>hy.2)
  let J := (i : I)×(q : Q)×Base i q
  let sites (j : J) : CollarPoints C := ⟨representative P j.1 1,⟨j.2.2.val,j.2.2.property.1⟩⟩
  apply Finite.of_surjective (point G ∘ sites)
  intro c
  obtain ⟨p,rfl⟩ := Quotient.mk_surjective c
  obtain ⟨c,p⟩ := p
  obtain ⟨i,j⟩ := c
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective j
  have coset : g • representative P i 1=representative P i g := by
    change Coset.mk i (QuotientGroup.mk (g*1))=_
    rw [mul_one]
    rfl
  let u := g⁻¹ • p.val
  have inside : u∈C (representative P i 1) := by
    have image := move g⁻¹ (representative P i g) p.val p.property
    rw [←coset,inv_smul_smul] at image
    exact image
  obtain ⟨h,hP,q,read⟩ := bound i u inside
  have fixed : h⁻¹ • representative P i (1:G)=representative P i 1 :=
    (fixes_rep P i 1 h⁻¹).mpr (by simpa only [inv_one,one_mul,mul_one] using (P i).inv_mem hP)
  have back : h⁻¹ • u∈C (representative P i 1) := by
    have hit := move h⁻¹ (representative P i 1) u inside
    rw [fixed] at hit
    exact hit
  have near : D.d (h⁻¹ • u) (centre i q)≤r i := by
    have m := iso h⁻¹ u (h • centre i q)
    rw [inv_smul_smul] at m
    exact m.trans_le read
  let k : J := ⟨i,q,⟨h⁻¹ • u,back,near⟩⟩
  have reconstruct : (g*h) • sites k=(⟨representative P i g,p⟩ : CollarPoints C) := by
    have hp : h • representative P i (1:G)=representative P i 1 :=
      (fixes_rep P i 1 h).mpr (by simpa only [inv_one,one_mul,mul_one] using hP)
    have eq : (g*h) • representative P i 1=representative P i g := by rw [mul_smul,hp,coset]
    apply Sigma.ext eq
    have same : ∀ x,x∈C ((g*h) • representative P i 1) ↔ x∈C (representative P i g) := by rw [eq]; exact fun _=>Iff.rfl
    apply (Subtype.heq_iff_coe_eq same).mpr
    change (g*h) • (h⁻¹ • (g⁻¹ • p.val))=p.val
    rw [mul_smul,smul_inv_smul,smul_inv_smul]
  exact ⟨k,(orbit_move (g*h) (sites k)).symm.trans (congrArg (point G) reconstruct)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_collar_point_orbits_from_base_centers
