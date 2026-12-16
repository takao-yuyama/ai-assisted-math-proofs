import WNPlaneCyclic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion

/-! The group-theoretic end of the finite-action argument. The subgroup of
automorphisms with finite-index fixed subgroup is normal. Finiteness of its
quotient, with a finitely generated acting group and finite individual
orbits, implies finiteness of the entire action image. -/
namespace WellNestedWordProblem.FixedAction
variable {F K : Type} [Group F] [Group K]

def fixed (f : MulAut K) : Subgroup K := f.toMonoidHom.eqLocus (MonoidHom.id _)

private theorem fixed_one : fixed (1 : MulAut K)=⊤ := by exact top_unique (fun _ _ => rfl)

def almost (ρ : F→*MulAut K) : Subgroup F where
  carrier := {g | (fixed (ρ g)).FiniteIndex}
  one_mem' := by simp only [Set.mem_ofPred_eq,map_one,fixed_one]; infer_instance
  mul_mem' := by
    intro x y (hx : (fixed (ρ x)).FiniteIndex) (hy : (fixed (ρ y)).FiniteIndex)
    exact Subgroup.finiteIndex_of_le (H:=fixed (ρ x)⊓fixed (ρ y)) (by
      intro z hz
      change (ρ (x*y)) z=z
      change (ρ x) z=z ∧ (ρ y) z=z at hz
      simp [map_mul,MulAut.mul_apply,hz])
  inv_mem' := by
    intro x (hx : (fixed (ρ x)).FiniteIndex)
    exact Subgroup.finiteIndex_of_le (H:=fixed (ρ x)) (by
      intro z (hz : ρ x z=z)
      change (ρ x⁻¹) z=z
      rw [map_inv,←hz]; exact (ρ x).symm_apply_apply z |>.trans hz.symm)

instance instNormalAlmost (ρ : F→*MulAut K) : (almost ρ).Normal where
  conj_mem x (hx : (fixed (ρ x)).FiniteIndex) h := by
    let A := fixed (ρ x)
    let B := A.map (ρ h).toMonoidHom
    have _ : B.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff]
      change ((fixed (ρ x)).map (ρ h : K→*K)).index≠0
      rw [Subgroup.index_map_equiv]
      exact hx.index_ne_zero
    apply Subgroup.finiteIndex_of_le (H:=B)
    intro k hk
    obtain ⟨z,(hz : ρ x z=z),rfl⟩ := hk
    change (ρ (h*x*h⁻¹)) ((ρ h) z)=(ρ h) z
    simp [MulAut.mul_apply,hz]

theorem quotient_torsion (ρ : F→*MulAut K) (periods : ∀ g,IsOfFinOrder (ρ g)) :
    IsMulTorsion (F⧸almost ρ) := by
  intro q
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (almost ρ) q
  obtain ⟨n,pos,one⟩ := (periods g).exists_pow_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,pos,?_⟩
  rw [←map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  change (fixed (ρ (g^n))).FiniteIndex
  rw [map_pow,one,fixed_one]
  infer_instance

private theorem finite_from_fixed (ρ : F→*MulAut K) (orbits : ∀x, (Set.range (fun g:F => (ρ g) x)).Finite)
    (J : Subgroup K) [J.FiniteIndex] (fixes : ∀ g x,x∈J → ρ g x=x) : Finite ρ.range := by
  classical
  obtain ⟨rs,rep⟩ := WNPlane.right_reps J
  let I := rs.toFinset
  let O (r : I) := Set.range (fun g:F => (ρ g) r.val)
  let _ (r : I) : Finite (O r) := orbits _
  let score (f : ρ.range) (r : I) : O r := ⟨f.val r.val,by
    obtain ⟨g,hg⟩ := f.property
    exact ⟨g,congrArg (fun a : MulAut K => a r.val) hg⟩⟩
  apply Finite.of_injective score
  intro u v eq
  apply Subtype.ext
  apply MulEquiv.ext
  intro k
  obtain ⟨r,hr,inJ⟩ := rep k
  have at_r : u.val r=v.val r := congrArg Subtype.val (congrFun eq (⟨r,List.mem_toFinset.mpr hr⟩ : I))
  have fixedAt (w : ρ.range) : w.val (k*r⁻¹)=k*r⁻¹ := by
    obtain ⟨h,hh⟩ := w.property
    rw [←hh]; exact fixes _ _ inJ
  calc
    u.val k = u.val (k*r⁻¹)*u.val r := by simp
    _ = v.val (k*r⁻¹)*v.val r := by rw [fixedAt u,fixedAt v,at_r]
    _ = v.val k := by simp

theorem finite_image (ρ : F→*MulAut K) [Group.FG F] (orbits : ∀x, (Set.range (fun g:F => (ρ g) x)).Finite)
    (finite_quotient : Finite (F⧸almost ρ)) : Finite ρ.range := by
  classical
  let P := almost ρ
  let _ : P.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨S,gen⟩ := Group.fg_def.mp (inferInstance : Group.FG P)
  let σ := ρ.comp P.subtype
  let J := ⨅ s : S, fixed (σ s.val)
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iInf (fun s : S => s.val.property)
  have preserves (h : P) : ∀x∈J,σ h x=x := by
    have hh : h∈Subgroup.closure (S:Set P) := gen ▸ Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem z hz =>
      intro x hx
      exact (Subgroup.mem_iInf.mp hx ⟨z,hz⟩ : x∈fixed (σ z))
    | one => simp
    | mul _ _ _ _ a b => intro x hx; simp [map_mul,MulAut.mul_apply,a x hx,b x hx]
    | inv _ _ a =>
      intro x hx; rw [map_inv,←a x hx]
      exact (σ _).symm_apply_apply _ |>.trans (a x hx).symm
  let _ : Finite σ.range := finite_from_fixed σ (fun x => (orbits x).subset (by rintro _ ⟨z,rfl⟩; exact ⟨z.val,rfl⟩)) J preserves
  obtain ⟨rs,rep⟩ := WNPlane.right_reps P
  let score (s : σ.range × rs.toFinset) : ρ.range := ⟨s.1.val * ρ s.2.val,by
    obtain ⟨g,hg⟩ := s.1.property
    exact ⟨g.val*s.2.val,by rw [map_mul,←hg]; rfl⟩⟩
  apply Finite.of_surjective score
  rintro ⟨f,g,rfl⟩
  obtain ⟨r,hr,h⟩ := rep g
  let p : P := ⟨g*r⁻¹,h⟩
  refine ⟨(⟨σ p,⟨p,rfl⟩⟩,⟨r,List.mem_toFinset.mpr hr⟩),Subtype.ext ?_⟩
  change ρ (g*r⁻¹)*ρ r=ρ g
  simp

#print axioms quotient_torsion
#print axioms finite_image
end WellNestedWordProblem.FixedAction
