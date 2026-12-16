import WNSurfaceGraphCrosscapCensus
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {r b:ℕ}

private theorem handle_mem (rs:List (Fin r)) (a:Lit (Name r b)) :
    a∈rs.flatMap capPair ↔ ∃i∈rs,a.1=.inl i := by
  constructor
  · intro h; obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp h
    refine ⟨i,hi,?_⟩; simp [capPair] at hit; rcases hit with rfl|rfl <;> rfl
  · rintro ⟨i,hi,id⟩; refine List.mem_flatMap.mpr ⟨i,hi,?_⟩
    obtain ⟨n,s⟩:=a; change n=.inl i at id; subst n; cases s <;> simp [capPair]

private theorem cap_simple (rs:List (Fin r)) (no:rs.Nodup) : (rs.flatMap (capPair (b:=b))).Nodup := by
  induction rs with
  | nil=>exact .nil
  | cons i rs ih=>
    obtain ⟨fresh,h⟩:=List.nodup_cons.mp no
    have absent (s:Bool) : ((Sum.inl i:Name r b),s)∉rs.flatMap capPair := by
      rw [handle_mem]; simpa using fresh
    simp [capPair,absent,ih h]

private theorem long_mem (a:Lit (Name r b)) : a∈pattern r b (.inr ()) ↔
    (∃i:Fin r,a.1=.inl i) ∨ (∃j:Fin b,a=(.inr j,true)) := by
  let rs:=List.ofFn (id:Fin r→Fin r)
  have eq : rs.flatMap (capPair (b:=b))=(List.ofFn (capPair (r:=r) (b:=b))).flatten := by simp [rs,List.flatMap_def,List.map_ofFn]
  rw [pattern,←eq,List.mem_append,handle_mem]; simp [rs,List.mem_ofFn,eq_comm]

private theorem long_nodup (r b:ℕ) : (pattern r b (.inr ())).Nodup := by
  let rs:=List.ofFn (id:Fin r→Fin r)
  have eq : rs.flatMap (capPair (b:=b))=(List.ofFn (capPair (r:=r) (b:=b))).flatten := by simp [rs,List.flatMap_def,List.map_ofFn]
  rw [pattern,←eq,List.nodup_append]
  refine ⟨cap_simple _ (List.nodup_ofFn.mpr Function.injective_id),List.nodup_ofFn.mpr ?_,?_⟩
  · intro i j h; exact Sum.inr.inj (congrArg Prod.fst h)
  · intro x hx y hy same
    obtain ⟨i,_,left⟩:=(handle_mem _ _).mp hx
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hy
    rw [same] at left; cases left

private theorem unique_face (q s:Faces b) {a:Lit (Name r b)} (fst:a∈pattern r b q) (snd:a∈pattern r b s) : q=s := by
  rcases q with i|u <;> rcases s with j|v
  · simp [pattern] at fst snd; rw [fst] at snd; exact congrArg Sum.inl (Sum.inr.inj (congrArg Prod.fst snd))
  · cases v; simp [pattern] at fst; subst a; simp [long_mem] at snd
  · cases u; simp [pattern] at snd; subst a; simp [long_mem] at fst
  · cases u; cases v; rfl

theorem all_once (r b:ℕ) : Function.Bijective (letterAt (pattern r b)) := by
  constructor
  · rintro ⟨q,i⟩ ⟨s,j⟩ eq
    change (pattern r b q).get i=(pattern r b s).get j at eq
    have same:=unique_face q s (List.get_mem (pattern r b q) i) (eq.symm ▸ List.get_mem (pattern r b s) j)
    subst s
    have no : (pattern r b q).Nodup := by
      rcases q with j|u
      · simp [pattern]
      · cases u; exact long_nodup ..
    have old:=no.injective_get eq; cases old; rfl
  · rintro ⟨i|j,s⟩
    · have mem : ((.inl i:Name r b),s)∈pattern r b (.inr ()) := (long_mem _).mpr (Or.inl ⟨i,rfl⟩)
      obtain ⟨a,reads⟩:=List.mem_iff_get.mp mem; exact ⟨⟨.inr (),a⟩,reads⟩
    · cases s
      · exact ⟨⟨.inl j,⟨0,by simp [pattern]⟩⟩,rfl⟩
      · have mem : ((.inr j:Name r b),true)∈pattern r b (.inr ()) := (long_mem _).mpr (Or.inr ⟨j,rfl⟩)
        obtain ⟨a,reads⟩:=List.mem_iff_get.mp mem; exact ⟨⟨.inr (),a⟩,reads⟩

#print axioms all_once
end WellNestedWordProblem.SurfaceGraph.Crosscap
