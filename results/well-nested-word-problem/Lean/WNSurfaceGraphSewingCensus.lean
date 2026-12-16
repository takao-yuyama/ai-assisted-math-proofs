import WNSurfaceGraphSewingWords
import WNSurfaceGraphQuadraticSums
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon
variable {I E:Type} {X:I→Type} (D:Datum X E) (van:E→Prop)

def frontWord (e:E) := rename (Sigma.mk (D.src e)) (D.front e)
def backWord (e:E) := rename (Sigma.mk (D.dst e)) (D.back e)
def vertexWords (l:List E) := l.flatMap (fun e=>frontWord D e++backWord D e)
noncomputable def arcWords (l:List E) : Word (Alph X van) :=
  l.flatMap (fun e=>arcWord van e true++arcWord van e false)

theorem arranged (l:List E) :
    (rows D van l).flatten.Perm (rename Sum.inl (vertexWords D l)++arcWords (X:=X) van l) := by
  let u (e:E) : Word (Alph X van) := rename Sum.inl (frontWord D e++backWord D e)
  let v (e:E) : Word (Alph X van) := arcWord van e true++arcWord van e false
  have step (e:E) : (circuit D van e).Perm (u e++v e) := by
    simpa [circuit,u,v,frontWord,backWord,rename,tag,Function.comp_def,List.append_assoc] using
      shuffle (rename (tag van (D.src e)) (D.front e)) (arcWord van e true)
        (rename (tag van (D.dst e)) (D.back e)) (arcWord van e false)
  have changeAll : (rows D van l).flatten.Perm (l.flatMap (fun e=>u e++v e)) := by
    change (l.map (circuit D van)).flatten.Perm _
    simpa only [List.flatMap_def] using (List.Perm.refl l).flatMap (fun e _=>step e)
  apply changeAll.trans
  have split:=shuffle_many l u v
  simpa [u,v,vertexWords,arcWords,rename,List.map_flatMap,Function.comp_def] using split

theorem only_arc {l:List E} {a:Lit (Alph X van)} (h:a∈arcWords van l) :
    ∃e∈l,∃k:¬van e,a.1=.inr ⟨e,k⟩ := by
  classical
  obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp h
  by_cases out:van e
  · simp [arcWord,out] at hit
  · refine ⟨e,he,out,?_⟩
    simp [arcWord,out] at hit
    rcases hit with rfl|rfl <;> rfl

theorem quadratic_arcs (l:List E) (h:l.Nodup) : Quadratic (arcWords (X:=X) van l) := by
  classical
  induction l with
  | nil=>exact ⟨.nil,by simp [arcWords]⟩
  | cons e l ih=>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    change Quadratic ((arcWord van e true++arcWord van e false)++arcWords van l)
    by_cases out:van e
    · simpa [arcWord,out] using ih tail
    · simp only [arcWord,dite_eq_right out,List.singleton_append,List.cons_append,List.nil_append]
      let a:Lit (Alph X van):=(.inr ⟨e,out⟩,true)
      have pair:Quadratic [a,WellNestedWordProblem.SurfaceGraph.Polygon.flip a] := ⟨by simp [a,WellNestedWordProblem.SurfaceGraph.Polygon.flip],fun x hx=>by
        rcases List.mem_cons.mp hx with rfl|mem
        · simp
        · obtain rfl := List.mem_singleton.mp mem; simp⟩
      apply combine pair (ih tail)
      intro p hp y hy eq
      obtain ⟨k,hk,ok,id⟩ := only_arc van hy
      have loc:p.1=(.inr ⟨e,out⟩ : Alph X van) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl <;> rfl
      rw [←eq,loc] at id
      have key:e=k := congrArg Subtype.val (Sum.inr.inj id)
      exact fresh (key ▸ hk)

theorem total_quadratic (l:List E) (no:l.Nodup) (vertices:Quadratic (vertexWords D l)) :
    Quadratic (rows D van l).flatten := by
  apply Quadratic.perm _ (arranged D van l).symm
  apply combine (quadratic_rename Sum.inl Sum.inl_injective _ vertices) (quadratic_arcs van l no)
  intro a ha b hb eq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨e,_,_,id⟩ := only_arc van hb
  rw [←eq] at id; cases id

#print axioms total_quadratic
end WellNestedWordProblem.SurfaceGraph.Sewing
