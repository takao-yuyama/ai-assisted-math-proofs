import WNGraphPairPivotDichotomy
namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid WellNestedWordProblem.GraphPair.PeripheralHNN
variable {I E:Type} [Fintype I] [DecidableEq E] [Nontrivial E]

/-- In every basis, each generator occurs at least twice among all
the peripheral words of an irreducible noncyclic free group pair. -/
theorem double_use (w:Multiword I E) (irr:¬HasFreeSplitting w) (a:Direction E):
    2≤∑i,multiplicity a (w i):=by
  classical
  by_contra! few
  obtain ⟨x,nx⟩:=exists_ne a.1
  let _ :Nonempty (Side (offPivot a.1) true):=⟨x,by simp [offPivot,nx]⟩
  let A:=Remaining a.1
  have base (k:I) (gone:multiplicity a (w k)=0):∃b:A,pivotFactor a.1 (eval (w k))=Coprod.inl b:=
    absent_base a (w k) (avoids_of_zero a _ gone)
  rcases pivot_census a w (by omega) with none|⟨i,count,others⟩|⟨i,j,ne,hi,hj,_⟩
  · apply irr
    refine ⟨A,Multiplicative ℤ,inferInstance,inferInstance,inferInstance,inferInstance,pivotFactor a.1,fun k=>?_⟩
    obtain ⟨b,hb⟩:=base k (none k);exact ⟨1,Or.inl ⟨b,by simp [hb]⟩⟩
  · have le:=Finset.single_le_sum (fun j _=>Nat.zero_le (multiplicity a (w j))) (Finset.mem_univ i)
    have one:multiplicity a (w i)=1:=by omega
    obtain ⟨g,s,b,h⟩:=exact_one a (w i) one
    let θ:=orient A s
    let η:=StableShear.changeBasis b⁻¹
    let φ:FreeGroup E≃*Whole A:=((pivotFactor a.1).trans θ).trans η
    apply irr
    refine ⟨A,Multiplicative ℤ,inferInstance,inferInstance,inferInstance,inferInstance,φ,fun k=>?_⟩
    by_cases same:k=i
    · subst k
      have eq:θ (g⁻¹*pivotFactor a.1 (eval (w i))*g)=stable A*Coprod.inl b:=by
        rw [h,map_mul,orient_first,orient_base]
      have shifted:(η (θ g))⁻¹*φ (eval (w i))*η (θ g)=η (stable A*Coprod.inl b):=by
        rw [←eq];simp [φ]
      refine ⟨η (θ g),Or.inr ⟨StableShear.unit,?_⟩⟩
      rw [shifted];simpa [η] using (StableShear.once b b).symm
    · obtain ⟨v,hv⟩:=base k (others k same)
      refine ⟨1,Or.inl ⟨v,?_⟩⟩
      simp [φ,hv,θ,η,orient_base,StableShear.changeBasis]
  · have bound:∑k∈({i,j}:Finset I),multiplicity a (w k)≤∑k,multiplicity a (w k):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>Nat.zero_le _)
    simp [ne,hi,hj] at bound
    omega
#print axioms double_use
end WellNestedWordProblem.GraphPair.Whitehead
