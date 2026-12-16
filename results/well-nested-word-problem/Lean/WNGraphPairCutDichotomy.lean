import WNGraphPairCutFactors

namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid WellNestedWordProblem.GraphPair.PeripheralAmalgam
variable {I E:Type} [Fintype I]

/-- An explicit cyclic amalgam with proper attaching images. All rows
are conjugate into vertex groups. -/
def RelativeAmalgam (w:Multiword I E) : Prop :=
  ∃(A B:Type) (_:Group A) (_:Group B) (_:Nontrivial B) (u:A), u≠1 ∧
    Subgroup.zpowers u≠⊤ ∧ ∃φ:FreeGroup E≃*Amalgam (Subgroup.zpowers u) B,
    ∀i,∃g:Amalgam (Subgroup.zpowers u) B,∃s:Bool,
      g⁻¹*φ (eval (w i))*g∈(PushoutI.of (φ:=attach (Subgroup.zpowers u) B) s).range

/-- An explicit pair of cyclic factors. The peripheral rows are powers
of one of the two generators, or conjugate to their product. -/
def PantsRows (w:Multiword I E) : Prop :=
  ∃(A B:Type) (_:Group A) (_:Group B) (u:A) (v:B),u≠1 ∧ v≠1 ∧
    Subgroup.zpowers u=⊤ ∧ Subgroup.zpowers v=⊤ ∧ ∃φ:FreeGroup E≃*Coprod A B,
    ∀i,∃g:Coprod A B, g⁻¹*φ (eval (w i))*g∈Coprod.inl.range ∨
      g⁻¹*φ (eval (w i))*g∈Coprod.inr.range ∨ g⁻¹*φ (eval (w i))*g=Coprod.inl u*Coprod.inr v

omit [Fintype I] in
private theorem switched {A B:Type} [Group A] [Group B] {u:A} {v:B} (q:I→Coprod A B)
    (h:∀i,∃g:Coprod A B,g⁻¹*q i*g∈Coprod.inl.range ∨ g⁻¹*q i*g∈Coprod.inr.range ∨
      g⁻¹*q i*g=Coprod.inl u*Coprod.inr v) :
    ∀i,∃g:Coprod B A,g⁻¹*Coprod.swap A B (q i)*g∈Coprod.inl.range ∨
      g⁻¹*Coprod.swap A B (q i)*g∈Coprod.inr.range ∨
      g⁻¹*Coprod.swap A B (q i)*g=Coprod.inl v*Coprod.inr u := by
  intro i
  obtain ⟨g,gr⟩:=h i
  let s:=Coprod.swap A B
  rcases gr with ⟨a,ha⟩|⟨b,hb⟩|mix
  · refine ⟨s g,Or.inr (Or.inl ⟨a,?_⟩)⟩
    simpa [s] using congrArg s ha
  · refine ⟨s g,Or.inl ⟨b,?_⟩⟩
    simpa [s] using congrArg s hb
  · have eq:=congrArg s mix
    simp [s] at eq
    refine ⟨s g*Coprod.inr u,Or.inr (Or.inr ?_)⟩
    calc
      _ = (Coprod.inr u)⁻¹*((s g)⁻¹*s (q i)*s g)*Coprod.inr u := by dsimp only [s]; group
      _ = _ := by rw [show (s g)⁻¹*s (q i)*s g=_ from eq]; group

omit [Fintype I] in
private theorem not_unit_left {A B:Type} [Group A] [Group B] [Nontrivial A] [Nontrivial B]
    {w:Multiword I E} (unsplit:¬HasFreeSplitting w) (φ:FreeGroup E≃*Coprod A B) (u:A) (v:B)
    (rows:∀i,∃g:Coprod A B,g⁻¹*φ (eval (w i))*g∈Coprod.inl.range ∨
      g⁻¹*φ (eval (w i))*g∈Coprod.inr.range ∨ g⁻¹*φ (eval (w i))*g=Coprod.inl u*Coprod.inr v) : u≠1 := by
  rintro rfl
  apply unsplit
  refine ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,φ,fun i=>?_⟩
  obtain ⟨g,inside⟩:=rows i
  refine ⟨g,?_⟩
  rcases inside with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨v,by simpa using h.symm⟩

/-- In the inverse-invariant case a nontrivial two-edge cut of a
freely indecomposable pair gives either a nontrivial cyclic splitting
relative to every peripheral or the three boundary types of pants. -/
theorem amalgam_or_pants (w:Multiword I E) (unsplit:¬HasFreeSplitting w) (c:Direction E→Bool)
    (inv:∀d,c (opposite d)=c d) (small:cutSize w c≤2)
    (yes:∃x,sideColor c x=true) (no:∃x,sideColor c x=false) : RelativeAmalgam w ∨ PantsRows w := by
  let b:=sideColor c
  let A:=FreeGroup (Side b true)
  let B:=FreeGroup (Side b false)
  let φ:=decomposition b
  let _ : Nonempty (Side b true):=⟨⟨yes.choose,yes.choose_spec⟩⟩
  let _ : Nonempty (Side b false):=⟨⟨no.choose,no.choose_spec⟩⟩
  obtain ⟨u,v,rows⟩:=cut_factors w c inv small
  let ψ:=φ.trans (MulEquiv.coprodComm A B)
  have rev:=switched (fun i=>φ (eval (w i))) rows
  have nu:=not_unit_left unsplit φ u v rows
  have nv:=not_unit_left unsplit ψ v u rev
  by_cases cu:Subgroup.zpowers u=⊤
  · by_cases cv:Subgroup.zpowers v=⊤
    · exact Or.inr ⟨A,B,inferInstance,inferInstance,u,v,nu,nv,cu,cv,φ,rows⟩
    · exact Or.inl ⟨B,A,inferInstance,inferInstance,inferInstance,v,nv,cv,ψ.trans (regroup (Subgroup.zpowers v) A),
        relative_regroup v u (fun i=>ψ (eval (w i))) rev⟩
  · exact Or.inl ⟨A,B,inferInstance,inferInstance,inferInstance,u,nu,cu,φ.trans (regroup (Subgroup.zpowers u) B),
      relative_regroup u v (fun i=>φ (eval (w i))) rows⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.amalgam_or_pants
