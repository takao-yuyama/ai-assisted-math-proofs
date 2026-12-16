import WellNestedWordProblem.MalnormalSpecialQuotients.VertexQuotientSheets
import WellNestedWordProblem.MalnormalSpecialQuotients.ExactCorePortPairing

/-! Add a common regular quotient coordinate to the finite
vertex sheets. After padding with copies the degrees agree,
and all fixed points read exactly the prescribed kernels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open scoped BigOperators
noncomputable section
variable {I Q : Type} [Fintype I] [Group Q] [Finite Q]
variable {A W : I → Type} [∀ i,Group (A i)] [∀ i,MulAction (A i) (W i)]
variable [∀ i,Finite (W i)] [∀ i,Nonempty (W i)]

theorem regularize_finite_orbit_observations (q : ∀ i,A i→*Q)
    (kernel : ∀ i g,q i g=1 → ∀ x : W i,g • x=x) :
    ∃ d : ℕ,0<d ∧ ∃ (f : ∀ i,A i→*Equiv.Perm (Fin d)) (pack : ∀ i,W i×Q↪Fin d),
      (∀ i (g : A i) (x : W i) (p : Q),f i g (pack i (x,p))=pack i (g • x,q i g*p)) ∧
      ∀ i g u,f i g u=u↔q i g=1 := by
  classical
  let size (i : I) := Nat.card (W i×Q)
  let d := ∏ i : I,size i
  let n (i : I) := ∏ j ∈ Finset.univ.erase i,size j
  let X (i : I) := (W i×Q)×Fin (n i)
  have positive (i : I) : 0<size i := Nat.card_pos
  have room (i : I) : 0<n i := Finset.prod_pos fun j _=>positive j
  have balance (i : I) : Nat.card (X i)=Nat.card (Fin d) := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]
    change size i*n i=d
    rw [mul_comm]
    exact Finset.prod_erase_mul Finset.univ size (Finset.mem_univ i)
  let chart (i : I) := (Finite.card_eq.mp (balance i)).some
  let z (i : I) : Fin (n i) := ⟨0,room i⟩
  let _ (i : I) : MulAction (A i) (X i) := {
    smul := fun g x=>((g • x.1.1,q i g*x.1.2),x.2)
    one_smul := fun x=>Prod.ext (Prod.ext (one_smul _ _) (by
      change q i 1*x.1.2=x.1.2
      rw [map_one,one_mul])) rfl
    mul_smul := fun g h x=>Prod.ext (Prod.ext (mul_smul g h x.1.1) (by
      change q i (g*h)*x.1.2=q i g*(q i h*x.1.2)
      rw [map_mul,mul_assoc])) rfl }
  let act (i : I) := MulAction.toPermHom (A i) (X i)
  let f (i : I) := (chart i).permCongrHom.toMonoidHom.comp (act i)
  let pack (i : I) : W i×Q↪Fin d :=
    ⟨fun u=>chart i (u,z i),fun u v eq=>congrArg Prod.fst ((chart i).injective eq)⟩
  have read (i : I) (g : A i) (x : W i) (p : Q) (j : Fin (n i)) :
      f i g (chart i ((x,p),j))=chart i ((g • x,q i g*p),j) := by
    change chart i (act i g ((chart i).symm (chart i ((x,p),j))))=_
    rw [(chart i).symm_apply_apply]
    rfl
  refine ⟨d,Finset.prod_pos (fun i _=>positive i),f,pack,fun i g x p=>read i g x p (z i),?_⟩
  intro i g u
  obtain ⟨⟨⟨x,p⟩,j⟩,rfl⟩ := (chart i).surjective u
  rw [read,(chart i).injective.eq_iff]
  constructor
  · intro fix
    exact mul_right_cancel ((congrArg (fun t : X i=>t.1.2) fix).trans (one_mul p).symm)
  · intro trivial
    rw [kernel i g trivial x,trivial,one_mul]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.regularize_finite_orbit_observations
