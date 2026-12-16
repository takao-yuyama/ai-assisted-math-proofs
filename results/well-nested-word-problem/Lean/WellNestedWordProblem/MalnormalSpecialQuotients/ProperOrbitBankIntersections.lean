import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.CubicalGeometry.LinkFiniteBalls

/-! For a proper action, the intersection of two cocompact
invariant sets has finitely many orbits under the intersection
of the two subgroups. Finite transporters suffice. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G V : Type} [Group G] [MulAction G V]

theorem intersect_orbit_banks_of_finite_transporters
    (proper : ∀ a b : V, Finite {g : G // g • a=b})
    {P Q : Subgroup G} {S T : Set V} (first : HasOrbitBank P S) (second : HasOrbitBank Q T) :
    HasOrbitBank (P ⊓ Q) (S ∩ T) := by
  obtain ⟨I,fi,a,hS⟩ := first
  obtain ⟨J,fj,b,hT⟩ := second
  let _ : Finite I := fi
  let _ : Finite J := fj
  let Move (i : I) (j : J) := {g : G // g • a i=b j}
  let _ (i : I) (j : J) : Finite (Move i j) := proper (a i) (b j)
  let Data := Σ i : I, Σ j : J, Move i j
  let Good := {d : Data // ∃ (p : P) (q : Q), q.val⁻¹*p.val=d.2.2.val}
  have reps (d : Good) : ∃ (p : P) (q : Q),
      q.val⁻¹*p.val=d.val.2.2.val ∧ p.val • a d.val.1=q.val • b d.val.2.1 := by
    obtain ⟨p,q,eq⟩ := d.property
    refine ⟨p,q,eq,?_⟩
    have read := d.val.2.2.property
    rw [←eq,mul_smul] at read
    exact (inv_smul_eq_iff.mp read)
  choose p q eq shared using reps
  let site (d : Good) := (p d).val • a d.val.1
  refine ⟨Good,inferInstance,site,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨d,g,rfl⟩
    constructor
    · rw [←hS]
      exact ⟨d.val.1,⟨g.val*(p d).val,P.mul_mem g.property.1 (p d).property⟩,mul_smul ..⟩
    · rw [←hT]
      refine ⟨d.val.2.1,⟨g.val*(q d).val,Q.mul_mem g.property.2 (q d).property⟩,?_⟩
      change (g.val*(q d).val) • b d.val.2.1 = g.val • site d
      rw [mul_smul,←shared d]
  · rintro v ⟨vs,vt⟩
    obtain ⟨i,u,hu⟩ := hS.symm ▸ vs
    obtain ⟨j,w,hw⟩ := hT.symm ▸ vt
    have across : (w.val⁻¹*u.val) • a i=b j := by
      rw [mul_smul,hu,←hw,inv_smul_smul]
    let d : Good := ⟨⟨i,j,⟨_,across⟩⟩,u,w,rfl⟩
    have read : (q d).val⁻¹*(p d).val=w.val⁻¹*u.val := eq d
    have same : u.val*(p d).val⁻¹=w.val*(q d).val⁻¹ := by
      calc
        _ = w.val*(w.val⁻¹*u.val)*(p d).val⁻¹ := by group
        _ = _ := by rw [←read];group
    let g : ↥(P ⊓ Q) := ⟨u.val*(p d).val⁻¹,P.mul_mem u.property (P.inv_mem (p d).property),
      same.symm ▸ Q.mul_mem w.property (Q.inv_mem (q d).property)⟩
    refine ⟨d,g,?_⟩
    change (u.val*(p d).val⁻¹) • ((p d).val • a i)=v
    rw [mul_smul,inv_smul_smul,hu]

theorem intersect_orbit_banks_of_finite_stabilizers (proper : ∀ v : V, Finite (MulAction.stabilizer G v))
    {P Q : Subgroup G} {S T : Set V} (first : HasOrbitBank P S) (second : HasOrbitBank Q T) :
    HasOrbitBank (P ⊓ Q) (S ∩ T) := by
  exact intersect_orbit_banks_of_finite_transporters
    (fun a b => (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters a b (proper a)).to_subtype) first second

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.intersect_orbit_banks_of_finite_stabilizers
