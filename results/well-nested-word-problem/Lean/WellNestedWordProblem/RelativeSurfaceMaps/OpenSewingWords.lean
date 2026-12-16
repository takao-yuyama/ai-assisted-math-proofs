import WNSurfaceGraphMatchedBoundaries
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Open
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {I E K:Type} {X C:I→Type} (D:Datum X E)
variable (W:(i:I)→C i→Word (X i)) (part:(E×Bool)⊕K≃(i:I)×C i)

def freeRim (k:K):Word (Vert X):=bundled W (part (.inr k))

theorem matching (once:∀i,Function.Bijective (letterAt (W i)))
    (given:∀s,sides D s=bundled W (part (.inl s)))
    (l:List E) (no:l.Nodup) (all:∀e,e∈l) (ls:List K) (unique:ls.Nodup) (onto:∀j,j∈ls):
    Quadratic (vertexWords D l++ls.flatMap (freeRim W part)):=by
  let z:=((ends l).map Sum.inl++ls.map Sum.inr:List ((E×Bool)⊕K))
  have simple:z.Nodup:=by
    apply List.nodup_append.mpr
    refine ⟨(ends_nodup l no).map Sum.inl_injective,unique.map Sum.inr_injective,?_⟩
    intro p hp q hq eq
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hq
    cases eq
  have cover (x:(i:I)×C i):x∈z.map part:=by
    obtain ⟨q,rfl⟩:=part.surjective x
    apply List.mem_map_of_mem
    cases q with
    | inl e=>exact List.mem_append_left _ (List.mem_map_of_mem (ends_all l all e))
    | inr k=>exact List.mem_append_right _ (List.mem_map_of_mem (onto k))
  have quad:=gathered _ (bundle_complete W once) _ (simple.map part.injective) cover
  rw [←ends_words D l]
  have sides':sides D=(fun s=>bundled W (part (Sum.inl s))):=funext given
  have open':freeRim W part=(fun k=>bundled W (part (.inr k))):=rfl
  rw [sides',open']
  simpa only [z,List.flatMap_map,List.flatMap_append,Function.comp_def] using quad

variable {D} (van:E→Prop)
def markedWord (k:K):Word (Alph X van):=rename Sum.inl (freeRim W part k)

theorem open_quadratic (once:∀i,Function.Bijective (letterAt (W i)))
    (given:∀s,sides D s=bundled W (part (.inl s)))
    (l:List E) (no:l.Nodup) (all:∀e,e∈l) (ls:List K) (unique:ls.Nodup) (onto:∀j,j∈ls):
    Quadratic ((rows D van l).flatten++ls.flatMap (markedWord W part van)):=by
  let v:=vertexWords D l
  let m:=ls.flatMap (freeRim W part)
  let f:Vert X→Alph X van:=Sum.inl
  have marks:ls.flatMap (markedWord W part van)=rename f m:=by
    change ls.flatMap (fun k=>rename f (freeRim W part k))=rename f m
    simp only [rename,m,List.map_flatMap]
  have q:Quadratic (rename f (v++m)++arcWords van l):=by
    apply combine (quadratic_rename f Sum.inl_injective _ (matching D W part once given l no all ls unique onto)) (quadratic_arcs van l no)
    intro a ha b hb eq
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨e,_,_,id⟩:=only_arc van hb
    rw [←eq] at id;cases id
  rw [marks]
  apply q.perm (List.Perm.symm ?_)
  have arr:= (arranged D van l).append (List.Perm.refl (rename f m))
  apply arr.trans
  have move:=List.perm_append_comm (l₁:=arcWords (X:=X) van l) (l₂:=rename f m)
  simpa only [rename,List.map_append,List.append_assoc,f,v] using (List.Perm.refl (rename f v)).append move

#print axioms open_quadratic
end WellNestedWordProblem.SurfaceGraph.Sewing.Open
