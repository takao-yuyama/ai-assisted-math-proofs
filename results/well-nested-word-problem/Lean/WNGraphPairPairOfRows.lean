import WNGraphPairRelativeLetters
namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid WellNestedWordProblem.GraphPair.PeripheralHNN WellNestedWordProblem.GraphPair.PeripheralAmalgam
variable {I E A:Type} [Group A]

private theorem full_stable (s:Bool) :
    let v:Multiplicative Int:=if s then StableShear.unit else StableShear.unit⁻¹
    Subgroup.zpowers v=⊤ := by
  intro v
  apply eq_top_iff.mpr
  intro n _
  cases s with
  | true =>
    refine ⟨n.toAdd,?_⟩
    apply Multiplicative.toAdd.injective
    change n.toAdd • (1:Int)=n.toAdd
    simp
  | false =>
    refine ⟨-n.toAdd,?_⟩
    apply Multiplicative.toAdd.injective
    change -n.toAdd • (-(1:Int))=n.toAdd
    simp

/-- Two distinct peripheral rows meet the stable generator once each.
A Nielsen change makes the first elliptic; the second supplies the
cyclic edge generator or the third boundary class of pants. -/
theorem two_single_rows [Nontrivial A] (w:Multiword I E) (unsplit:¬HasFreeSplitting w)
    (ρ:FreeGroup E≃*Whole A) (a b:A) (s:Bool)
    (rows:∀i,∃g:Whole A,g⁻¹*ρ (eval (w i))*g∈Coprod.inl.range ∨
      g⁻¹*ρ (eval (w i))*g=stable A*Coprod.inl a ∨
      g⁻¹*ρ (eval (w i))*g=signedStable A s*Coprod.inl b) : RelativeAmalgam w ∨ PantsRows w := by
  let θ:=StableShear.changeBasis a⁻¹
  let φ:=ρ.trans θ
  let u:=if s then a⁻¹*b else b*a
  let v:Multiplicative Int:=if s then StableShear.unit else StableShear.unit⁻¹
  have vgen:Subgroup.zpowers v=⊤:=full_stable s
  have nv:v≠1:=by cases s <;> decide
  have inside:∀i,∃g:Whole A,g⁻¹*φ (eval (w i))*g∈Coprod.inl.range ∨
      g⁻¹*φ (eval (w i))*g∈Coprod.inr.range ∨ g⁻¹*φ (eval (w i))*g=Coprod.inl u*Coprod.inr v := by
    intro i
    obtain ⟨g,h⟩:=rows i
    have tr: (θ g)⁻¹*φ (eval (w i))*θ g=θ (g⁻¹*ρ (eval (w i))*g) := by simp [φ]
    rcases h with ⟨x,hx⟩|first|second
    · exact ⟨θ g,Or.inl ⟨x,by rw [tr,←hx]; exact (StableShear.on_base a⁻¹ x).symm⟩⟩
    · refine ⟨θ g,Or.inr (Or.inl ⟨StableShear.unit,?_⟩)⟩
      rw [tr,first]
      simpa [θ] using (StableShear.once a a).symm
    · cases s with
      | true =>
        refine ⟨θ g*stable A,Or.inr (Or.inr ?_)⟩
        calc
          _ = (stable A)⁻¹*((θ g)⁻¹*φ (eval (w i))*θ g)*stable A := by group
          _ = _ := by
            rw [tr,second]
            change (stable A)⁻¹*(StableShear.changeBasis a⁻¹ (stable A*Coprod.inl b))*stable A=Coprod.inl (a⁻¹*b)*stable A
            rw [StableShear.once]; group
      | false =>
        refine ⟨θ g*(Coprod.inl b)⁻¹,Or.inr (Or.inr ?_)⟩
        calc
          _ = Coprod.inl b*((θ g)⁻¹*φ (eval (w i))*θ g)*(Coprod.inl b)⁻¹ := by group
          _ = _ := by
            rw [tr,second]
            change Coprod.inl b*StableShear.shear a⁻¹ ((stable A)⁻¹*Coprod.inl b)*(Coprod.inl b)⁻¹=Coprod.inl (b*a)*(stable A)⁻¹
            simp [map_mul,mul_assoc]
  have nu:u≠1:=by
    intro eq
    apply unsplit
    refine ⟨A,Multiplicative Int,inferInstance,inferInstance,inferInstance,inferInstance,φ,fun i=>?_⟩
    obtain ⟨g,hit⟩:=inside i
    refine ⟨g,?_⟩
    rcases hit with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr ⟨v,by simpa [eq] using h.symm⟩
  by_cases whole:Subgroup.zpowers u=⊤
  · exact Or.inr ⟨A,Multiplicative Int,inferInstance,inferInstance,u,v,nu,nv,whole,vgen,φ,inside⟩
  · exact Or.inl ⟨A,Multiplicative Int,inferInstance,inferInstance,inferInstance,u,nu,whole,
      φ.trans (PeripheralAmalgam.regroup _ _),relative_regroup u v (fun i=>φ (eval (w i))) inside⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.two_single_rows
