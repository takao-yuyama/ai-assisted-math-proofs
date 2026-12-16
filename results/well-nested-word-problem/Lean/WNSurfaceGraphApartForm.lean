import WNSurfaceGraphTwists
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {I:Type}

noncomputable def apartForm (a:Lit I) (L R:Word I) (left:Normal L) (right:Normal R)
    (away:¬uses (L++R) a.1) (separate:∀i,uses L i→¬uses R i) : Normal (a::(L++flip a::R)) := by
  have anchor := not_or.mp (fun e=>away ((uses_append ..).mpr e))
  let n := (left.change.thenDo right.change).thenDo (twist a L anchor.1)
  refine ⟨left.pairs++right.pairs,?_,?_,n,?_,?_⟩
  · simp only [keys,List.flatMap_append,List.nodup_append]
    refine ⟨left.simple,right.simple,?_⟩
    intro i hi j hj eq
    subst j; exact separate i (left.occurs i hi) (right.occurs i hj)
  · intro i hi
    rw [uses_apart]
    change i∈List.flatMap _ (_++_) at hi
    rw [List.flatMap_append] at hi
    exact (List.mem_append.mp hi).elim (fun h=>Or.inr (Or.inl (left.occurs i h))) (fun h=>Or.inr (Or.inr (right.occurs i h)))
  · intro G _ f i out
    have no := not_or.mp (fun e=>out ((uses_apart ..).mpr e))
    have absent := not_or.mp no.2
    change conjugateOn L _ _ i=f i
    rw [missed absent.1]
    exact (right.outside (left.change.sub f) i absent.2).trans (left.outside f i absent.1)
  · intro G _ f
    let u := left.change.sub f
    let v := right.change.sub u
    let final := conjugateOn L (lit v a) v
    have av : lit v a=lit f a := by
      change signed a.2 (right.change.sub u a.1)=_
      rw [right.outside _ _ anchor.2,show u a.1=f a.1 from left.outside _ _ anchor.1]; rfl
    have lr : value f R=value u R := val_eq R (fun i hi=>(left.outside f i (fun hl=>separate i hl hi)).symm)
    have hu : handles left.pairs u=handles left.pairs v :=
      handles_eq _ (fun i hi=>(right.outside u i (separate i (left.occurs i hi))).symm)
    have leftVal : handles left.pairs final=conj (lit v a) (handles left.pairs v) :=
      (handles_eq _ (fun i hi=>applied (left.occurs i hi) _ _)).trans (handles_conj ..)
    have rightVal : handles right.pairs final=handles right.pairs v :=
      handles_eq _ (fun i hi=>missed (fun hl=>separate i hl (right.occurs i hi)) _ _)
    change value f _=handles (_++_) final
    rw [val_cons,val_append,val_cons,lit_flip,left.correct f,lr,right.correct u,happ,leftVal,rightVal,av]
    change lit f a*(handles left.pairs u*((lit f a)⁻¹*handles right.pairs v))=_
    rw [hu]; simp [conj,mul_assoc]

end WellNestedWordProblem.SurfaceGraph.Polygon
