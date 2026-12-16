import WNGraphPairNonnormalDeletion
import WNGraphPairFreeProductBasis

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets
open Function
variable {I E:Type} [Fintype I] [DecidableEq E] [Fintype E] [Nontrivial E]

/-- A genuine splitting of the subgroup in which every surviving based
peripheral is conjugate into one of the factors. -/
def splitAfter (w:Multiword I E) (H:Subgroup (FreeGroup E)) (t:Tag w) (q:Sheet H):Prop:=
  ∃(A C:Type) (_:Group A) (_:Group C) (_:Nontrivial A) (_:Nontrivial C)
    (e:H≃*Monoid.Coprod A C),∀x u,¬deleted w H t q (atSheet H x) u →
      ∃k:Monoid.Coprod A C,k⁻¹*e (elevated w H x u)*k∈Monoid.Coprod.inl.range ∨
        k⁻¹*e (elevated w H x u)*k∈Monoid.Coprod.inr.range

/-- The clean-deletion theorem for a minimal rigid, non-pants multiword.
The finite-index clean subgroup is normal. All its finite-index
refinements, including nonnormal ones, are allowed. -/
theorem rigid_clean_cover (w:Multiword I E) (minimal:Minimal w) (unsplit:¬HasFreeSplitting w)
    (na:¬RelativeAmalgam w) (nh:¬RelativeHNN w) (np:¬PantsRows w):
    ∃K:Subgroup (FreeGroup E),K.Normal ∧ K.FiniteIndex ∧
      ∀(H:Subgroup (FreeGroup E)) [H.FiniteIndex],H≤K → ∀(t:Tag w)(q:Sheet H),¬splitAfter w H t q:=by
  classical
  refine ⟨(cleanMap w minimal).ker,inferInstance,inferInstance,?_⟩
  intro H _ sub t q hyp
  obtain ⟨A,C,gA,gC,ntA,ntC,e,elliptic⟩:=hyp
  obtain ⟨L,fin,f,b,⟨i,hi⟩,⟨j,hj⟩,left,right⟩:=basis_of_factors H.subtype Subtype.val_injective e
  have constant:=clean_deletion w H minimal unsplit na nh np sub t q f b (by
    intro x u survive
    obtain ⟨k,hk⟩:=elliptic x u survive
    let g:=f (e.symm k)
    have trans (y:H):g⁻¹*f y*g=f (e.symm (k⁻¹*e y*k)):=by simp [g]
    rcases hk with ⟨v,h⟩|⟨v,h⟩
    · exact ⟨g,true,by rw [trans,←h];exact left v⟩
    · exact ⟨g,false,by rw [trans,←h];exact right v⟩)
  have blocked:=constant i j
  simp [hi,hj] at blocked

#print axioms rigid_clean_cover
end WellNestedWordProblem.GraphPair.Whitehead.Sheets
