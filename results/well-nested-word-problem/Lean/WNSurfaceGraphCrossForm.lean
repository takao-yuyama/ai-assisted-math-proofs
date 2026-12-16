import WNSurfaceGraphPairChanges
import WNSurfaceGraphTwists
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {I:Type}
noncomputable def crossForm (a b:Lit I) (L M N P:Word I) (rest:Normal (N++M++L++P))
    (ha:¬uses (N++M++L++P) a.1) (hb:¬uses (N++M++L++P) b.1) (ne:a.1≠b.1) :
    Normal (a::(L++b::(M++flip a::(N++flip b::P)))) := by
  classical
  let C := crossingChange a b L M N P ne ha hb
  have unaffected {G:Type} [Group G] (f:I→G) (i:I) (ai:i≠a.1) (bi:i≠b.1) : C.sub f i=f i :=
    put_other ai bi f _
  refine ⟨(a.1,b.1)::rest.pairs,?_,?_,C.thenDo rest.change,?_,?_⟩
  · change (a.1::b.1::keys rest.pairs).Nodup
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨ne,fun h=>ha (rest.occurs _ h)⟩,fun h=>hb (rest.occurs _ h),rest.simple⟩
  · intro i hi
    change i∈a.1::b.1::keys rest.pairs at hi
    rw [uses_cross]
    rcases List.mem_cons.mp hi with eq|hi
    · exact Or.inl eq
    · exact Or.inr ((List.mem_cons.mp hi).imp id (rest.occurs _))
  · intro G _ f i no
    have neg := not_or.mp (fun e=>no ((uses_cross ..).mpr e))
    have right := not_or.mp neg.2
    change rest.change.sub (C.sub f) i=f i
    rw [rest.outside _ _ right.2,unaffected _ _ neg.1 right.1]
  · intro G _ f
    let u := C.sub f
    have old : value f (N++M++L++P)=value u (N++M++L++P) :=
      val_eq _ (fun i h=>(unaffected f i (fun e=>ha (e ▸ h)) (fun e=>hb (e ▸ h))).symm)
    change _=cross (rest.change.sub u a.1) (rest.change.sub u b.1)*handles rest.pairs (rest.change.sub u)
    rw [rest.outside _ _ ha,rest.outside _ _ hb,←rest.correct,←old]
    exact crossing_correct _ _ _ _ _ _ _ _ _ _
end WellNestedWordProblem.SurfaceGraph.Polygon
