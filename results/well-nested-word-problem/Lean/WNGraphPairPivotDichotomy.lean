import WNGraphPairPairOfRows
import WNGraphPairPivotCensus
namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid WellNestedWordProblem.GraphPair.PeripheralHNN
variable {I E:Type} [Fintype I] [DecidableEq E]

private noncomputable def pivotWithSign (a:Direction E) (s:Bool) :=
  (pivotFactor a.1).trans (orient (Remaining a.1) s)

private theorem no_pivot (a:Direction E) (s:Bool) (l:List (Direction E)) (n:multiplicity a l=0) :
    pivotWithSign a s (eval l)∈Coprod.inl.range := by
  obtain ⟨b,h⟩:=absent_base a l (avoids_of_zero a l n)
  exact ⟨b,by simp [pivotWithSign,h]⟩

private theorem transport (a:Direction E) (s:Bool) (l:List (Direction E)) (g:Whole (Remaining a.1)) :
    let θ:=orient (Remaining a.1) s
    (θ g)⁻¹*pivotWithSign a s (eval l)*θ g=θ (g⁻¹*pivotFactor a.1 (eval l)*g) := by
  simp [pivotWithSign]

/-- A basis letter occurring at most twice forces a relative cyclic
amalgam, a relative cyclic HNN decomposition, or the pants peripheral
pattern, whenever the pair has no relative free splitting. -/
theorem rare_pivot [Nontrivial E] (w:Multiword I E) (unsplit:¬HasFreeSplitting w)
    (a:Direction E) (bound:(∑i,multiplicity a (w i))≤2) :
    RelativeAmalgam w ∨ RelativeHNN w ∨ PantsRows w := by
  classical
  obtain ⟨x,nx⟩:=exists_ne a.1
  let _ : Nonempty (Side (offPivot a.1) true):=⟨⟨x,by simp [offPivot,nx]⟩⟩
  let A:=Remaining a.1
  have single (s:Bool) (b c:A) (t:Bool)
      (rows:∀i,∃g:Whole A,g⁻¹*pivotWithSign a s (eval (w i))*g∈Coprod.inl.range ∨
          g⁻¹*pivotWithSign a s (eval (w i))*g=stable A*Coprod.inl b ∨
          g⁻¹*pivotWithSign a s (eval (w i))*g=signedStable A t*Coprod.inl c) :
      RelativeAmalgam w ∨ RelativeHNN w ∨ PantsRows w :=
    (two_single_rows w unsplit (pivotWithSign a s) b c t rows).elim Or.inl (fun p=>Or.inr (Or.inr p))
  rcases pivot_census a w bound with none|⟨i,hi,others⟩|⟨i,j,ij,hi,hj,others⟩
  · exfalso
    apply unsplit
    refine ⟨A,Multiplicative Int,inferInstance,inferInstance,inferInstance,inferInstance,pivotWithSign a true,fun k=>⟨1,Or.inl ?_⟩⟩
    simpa using no_pivot a true (w k) (none k)
  · rcases hi with once|twice
    · obtain ⟨g,s,b,h⟩:=exact_one a (w i) once
      apply single s b b true
      intro k
      by_cases eq:k=i
      · subst k
        exact ⟨orient A s g,Or.inr (Or.inl (by rw [transport,h,map_mul,orient_first,orient_base]))⟩
      · exact ⟨1,Or.inl (by simpa using no_pivot a s (w k) (others k eq))⟩
    · obtain ⟨g,s,t,b,c,h⟩:=exact_two a (w i) twice
      have rows : ∀k,∃z:Whole A,z⁻¹*pivotWithSign a s (eval (w k))*z∈Coprod.inl.range ∨
          z⁻¹*pivotWithSign a s (eval (w k))*z=stable A*Coprod.inl b*(if s=t then stable A else (stable A)⁻¹)*Coprod.inl c := by
        intro k
        by_cases eq:k=i
        · subst k
          refine ⟨orient A s g,Or.inr ?_⟩
          rw [transport,h,map_mul,map_mul,map_mul,orient_first,orient_base,orient_second,orient_base]
        · exact ⟨1,Or.inl (by simpa using no_pivot a s (w k) (others k eq))⟩
      by_cases eq:s=t
      · exact Or.inl (repeated_sign w (pivotWithSign a s) b c (by simpa [eq] using rows))
      · simp [eq] at rows
        have nb:b≠1 := by
          rintro rfl
          apply unsplit
          refine ⟨A,Multiplicative Int,inferInstance,inferInstance,inferInstance,inferInstance,pivotWithSign a s,fun k=>?_⟩
          obtain ⟨z,hz⟩:=rows k
          refine ⟨z,Or.inl ?_⟩
          rcases hz with base|mix
          · exact base
          · exact ⟨c,by simpa using mix.symm⟩
        exact Or.inr (Or.inl (opposite_sign w (pivotWithSign a s) b c nb rows))
  · obtain ⟨g,s,b,h⟩:=exact_one a (w i) hi
    obtain ⟨z,t,c,l⟩:=exact_one a (w j) hj
    apply single s b c (decide (s=t))
    intro k
    by_cases ki:k=i
    · subst k
      exact ⟨orient A s g,Or.inr (Or.inl (by rw [transport,h,map_mul,orient_first,orient_base]))⟩
    · by_cases kj:k=j
      · subst k
        refine ⟨orient A s z,Or.inr (Or.inr ?_)⟩
        rw [transport,l,map_mul,orient_second,orient_base]
        simp [signedStable]
      · exact ⟨1,Or.inl (by simpa using no_pivot a s (w k) (others k ki kj))⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.rare_pivot
