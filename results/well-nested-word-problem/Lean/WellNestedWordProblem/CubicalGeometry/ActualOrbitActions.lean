import WellNestedWordProblem.MalnormalSpecialQuotients.FilledTreeAction

/-! An arbitrary surjective homomorphism transports the quotient action
on kernel orbits. Stabilizers are exact images and the full orbit space
is covered by the original representatives. -/
namespace WellNestedWordProblem.CubicalGeometry.OrbitActions
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
variable {G Q X:Type} [Group G] [Group Q] [MulAction G X]
variable (π:G→*Q) (sur:Function.Surjective π)

@[instance_reducible] noncomputable def induced : MulAction Q (Orbit π.ker X) :=
  let _:=action (V:=X) π.ker
  MulAction.compHom _ (QuotientGroup.quotientKerEquivOfSurjective π sur).symm.toMonoidHom

theorem move (g:G) (x:X) : letI:=induced (X:=X) π sur
    π g • vertex π.ker x=vertex π.ker (g•x):=by
  let e:=QuotientGroup.quotientKerEquivOfSurjective π sur
  let _:=action (V:=X) π.ker
  change e.symm (π g) • vertex π.ker x=_
  rw [show e.symm (π g)=QuotientGroup.mk' π.ker g from e.symm_apply_eq.mpr rfl]
  rfl

theorem stabilizer (x:X) : letI:=induced (X:=X) π sur
    MulAction.stabilizer Q (vertex π.ker x)=(MulAction.stabilizer G x).map π:=by
  letI:=induced (X:=X) π sur
  ext q
  obtain ⟨g,rfl⟩:=sur q
  constructor
  · intro h
    have eq:=MulAction.mem_stabilizer_iff.mp h
    rw [move π sur] at eq
    obtain ⟨n,hn⟩:=Quotient.exact eq
    have hit:n.val•x=g•x:=hn
    exact ⟨n.val⁻¹*g,MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul,←hit,inv_smul_smul]),
      by simp [show π n.val=1 from n.property]⟩
  · rintro ⟨h,fix,same⟩
    apply MulAction.mem_stabilizer_iff.mpr
    rw [←same,move π sur,MulAction.mem_stabilizer_iff.mp fix]

theorem finite_orbits (R:Finset X) (hits:∀x:X,∃g:G,g•x∈R) :
    letI:=induced (X:=X) π sur
    Finite (Orbit Q (Orbit π.ker X)):=by
  letI:=induced (X:=X) π sur
  let reps (r:R):=vertex Q (vertex π.ker r.val)
  apply Finite.of_surjective reps
  intro z
  induction z using Quotient.inductionOn with
  | h u=>
    induction u using Quotient.inductionOn with
    | h x=>
      obtain ⟨g,inside⟩:=hits x
      exact ⟨⟨g•x,inside⟩,(congrArg (vertex Q) (move π sur g x).symm).trans (vertex_smul (π g) _)⟩

#print axioms stabilizer
#print axioms finite_orbits
end WellNestedWordProblem.CubicalGeometry.OrbitActions
