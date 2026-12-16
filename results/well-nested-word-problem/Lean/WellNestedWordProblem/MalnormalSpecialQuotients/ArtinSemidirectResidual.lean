import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCosets
import WellNestedWordProblem.CubicalGeometry.FreeSeparation

/-! A free group on cosets, acted on by permutation of its basis,
gives a residually finite semidirect product when the coset
subgroup is a retract of a residually finite group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {B D X Y:Type} [Group B] [Group D]

theorem support (w:FreeGroup X) :
    ∃S:Finset X,∀f:X→X,(∀x∈S,f x=x) → FreeGroup.map f w=w := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅,fun _ _=>map_one _⟩
  | of x => exact ⟨{x},fun _ ok=>by simp [ok x (Finset.mem_singleton_self x)]⟩
  | inv_of w ih =>
    obtain ⟨S,fix⟩:=ih
    exact ⟨S,fun f ok=>by rw [map_inv,fix f ok]⟩
  | mul a b x y =>
    obtain ⟨S,p⟩:=x
    obtain ⟨T,q⟩:=y
    exact ⟨S∪T,fun f ok=>by rw [map_mul,p f (fun x hx=>ok x (Finset.mem_union_left _ hx)),q f (fun y hy=>ok y (Finset.mem_union_right _ hy))]⟩

theorem keeps_word [Nonempty X] (w:FreeGroup X) (nonzero:w≠1) :
    ∃S:Finset X,∀{Y:Type}(p:X→Y),Set.InjOn p (S:Set X) → FreeGroup.map p w≠1 := by
  classical
  obtain ⟨S,good⟩:=support w
  refine ⟨S,?_⟩
  intro Y p inj zero
  let s (y:Y):=if h:∃x∈S,p x=y then h.choose else Classical.choice (inferInstance:Nonempty X)
  have pick (x:X) (hx:x∈S) : s (p x)=x := by
    let h:∃j∈S,p j=p x:=⟨x,hx,rfl⟩
    simp only [s,dite_eq_left h]
    exact inj h.choose_spec.1 hx h.choose_spec.2
  have eq:=congrArg (FreeGroup.map s) zero
  rw [FreeGroup.map.comp,map_one,good (s∘p) pick] at eq
  exact nonzero eq

theorem finite_action_rf [Finite B] [MulAction B X] : Group.ResiduallyFinite (Permuted B X) := by
  let left:FreeGroup X→*Permuted B X:=SemidirectProduct.inl
  let right:Permuted B X→*B:=SemidirectProduct.rightHom
  have idx:left.range.FiniteIndex:=by
    rw [show left.range=right.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    exact inferInstanceAs ((⊥:Subgroup B).comap right).FiniteIndex
  let _ := idx
  let _ : IsFreeGroup left.range := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective (f:=left) SemidirectProduct.inl_injective)
  exact WellNestedWordProblem.CubicalGeometry.Schreier.virtually_free_residually_finite left.range

theorem detect {A Z:Type} [Group A] [Group Z] [Group.ResiduallyFinite Z] (p:A→*Z) (g:A) (ne:p g≠1) :
    ∃H:Subgroup A,H.FiniteIndex ∧ g∉H := by
  obtain ⟨K,hx⟩:=Group.exists_finiteIndexNormalSubgroup_notMem (p g) ne
  exact ⟨K.toSubgroup.comap p,inferInstance,hx⟩

theorem retract_permuted_rf [Group.ResiduallyFinite B] (H:Subgroup B) (r:B→*B) (into:∀g,r g∈H)
    (fix:∀g∈H,r g=g) : Group.ResiduallyFinite (Permuted B (B⧸H)) := by
  classical
  apply Group.residuallyFinite_iff_exists_finiteIndex.mpr
  intro g ne
  by_cases z:g.right=1
  · have nz:g.left≠1:=fun h=>ne (SemidirectProduct.ext h z)
    obtain ⟨S,faithful⟩:=keeps_word g.left nz
    obtain ⟨K,inj⟩:=finite_cosets H r into fix S
    let Q:=B⧸K.toSubgroup
    let D:=Q×Q
    let Y:=D⧸diagonal Q
    let φ:=pairMap r K
    let p:=cosetMap H (diagonal Q) φ (on_diagonal H r fix K)
    let ψ:=permutedMap φ p (cosetMap_equivariant H _ φ _)
    have finiteD:Finite D:=inferInstanceAs (Finite (Q×Q))
    let _:=finiteD
    let _ : Group.ResiduallyFinite (Permuted D Y):=finite_action_rf
    have nonzero : FreeGroup.map p g.left≠1 := faithful p inj
    exact detect ψ g (fun eq=>nonzero (congrArg SemidirectProduct.left eq))
  · exact detect (SemidirectProduct.rightHom:Permuted B (B⧸H)→*B) g z

#print axioms retract_permuted_rf
end WellNestedWordProblem.MalnormalSpecialQuotients.Artin

