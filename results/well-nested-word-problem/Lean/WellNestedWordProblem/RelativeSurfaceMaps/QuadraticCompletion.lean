import WNSurfaceGraphReorient
namespace WellNestedWordProblem.SurfaceGraph.Polygon.Open
open WellNestedWordProblem.SurfaceGraph.Schreier
variable {X J H:Type} [Group H]
def cancellations (l:List X):Word X:=l.flatMap (fun x=>[(x,true),(x,false)])

theorem cancellations_mem (l:List X) (a:Lit X):a∈cancellations l↔a.1∈l:=by
  rcases a with ⟨p,b⟩
  cases b <;> simp [cancellations]

theorem cancellations_nodup (l:List X) (h:l.Nodup):(cancellations l).Nodup:=by
  induction l with
  | nil=>exact .nil
  | cons p l ih=>
    obtain ⟨fresh,small⟩:=List.nodup_cons.mp h
    change ((p,true)::(p,false)::cancellations l).Nodup
    simp [cancellations_mem,fresh,ih small]

theorem cancellations_read (f:X→H) (l:List X):value f (cancellations l)=1:=by
  induction l with
  | nil=>rfl
  | cons p l ih=>change value f ((p,true)::(p,false)::cancellations l)=1; simp [lit,signed,ih]

theorem unique_occ (W:J→Word X) (ls:List J) (h:(ls.flatMap W).Nodup) (p q:Occ W)
    (lp:p.1∈ls) (lq:q.1∈ls) (eq:letterAt W p=letterAt W q):p=q:=by
  induction ls with
  | nil=>simp at lp
  | cons j ls ih=>
    obtain ⟨one,rest,apart⟩:=List.nodup_append.mp h
    obtain ⟨i,k⟩:=p;obtain ⟨v,m⟩:=q
    change i∈j::ls at lp;change v∈j::ls at lq
    rcases List.mem_cons.mp lp with rfl|li <;> rcases List.mem_cons.mp lq with rfl|lv
    · obtain rfl:k=m:=one.injective_get eq;rfl
    · exact (apart _ (List.get_mem _ k) _ (List.mem_flatMap.mpr ⟨v,lv,List.get_mem _ m⟩) eq).elim
    · exact (apart _ (List.get_mem _ m) _ (List.mem_flatMap.mpr ⟨i,li,List.get_mem _ k⟩) eq.symm).elim
    · exact ih rest li lv

/-- Add a cancelling pair for every unused generator to one chosen
marked word. This retains all boundary elements in the same free basis. -/
theorem complete [Fintype X] [Nonempty J] (W:J→Word X) (ls:List J) (simple:ls.Nodup)
    (onto:∀j,j∈ls) (q:Quadratic (ls.flatMap W)):
    ∃R:J→Word X,Function.Bijective (letterAt R) ∧ ∀j (f:X→H),value f (R j)=value f (W j):=by
  classical
  cases ls with
  | nil=>exact (List.not_mem_nil (onto (Classical.choice inferInstance))).elim
  | cons j ls=>
    let whole:=(j::ls).flatMap W
    let unused:=(Finset.univ.filter (fun x=>¬uses whole x)).toList
    let R (k:J):=if k=j then cancellations unused++W k else W k
    have fresh:j∉ls:=(List.nodup_cons.mp simple).1
    have mem (a:Lit X):a∈cancellations unused↔¬uses whole a.1:=by simp [cancellations_mem,unused]
    have small:ls.flatMap R=ls.flatMap W:=by
      apply List.flatMap_congr
      intro k hk
      have ne:k≠j:=fun h=>fresh (h ▸ hk)
      simp [R,ne]
    have total:(j::ls).flatMap R=cancellations unused++whole:=by
      change R j++ls.flatMap R=_
      rw [small];simp [R,whole,List.append_assoc]
    have nodup:((j::ls).flatMap R).Nodup:=by
      rw [total];apply List.nodup_append.mpr
      exact ⟨cancellations_nodup _ (Finset.nodup_toList _),q.simple,
        fun a ha b hb eq=>((mem a).mp ha) (eq ▸ uses_mem hb)⟩
    refine ⟨R,⟨fun p s e=>unique_occ R (j::ls) nodup p s (onto _) (onto _) e,?_⟩,?_⟩
    · intro a
      have hit:a∈(j::ls).flatMap R:=by
        rw [total,List.mem_append,mem]
        by_cases used:uses whole a.1
        · right
          obtain ⟨b,hb⟩:=used
          rcases signs (x:=a) (y:=(a.1,b)) rfl with e|e
          · exact e ▸ hb
          · have both:flip (a.1,b)∈whole:=q.paired _ hb
            simpa only [e,flip_twice] using both
        · exact Or.inl used
      obtain ⟨k,_,hk⟩:=List.mem_flatMap.mp hit
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hk
      exact ⟨⟨k,i⟩,hi⟩
    · intro k f
      by_cases h:k=j <;> simp [R,h,cancellations_read]
#print axioms complete
end WellNestedWordProblem.SurfaceGraph.Polygon.Open
