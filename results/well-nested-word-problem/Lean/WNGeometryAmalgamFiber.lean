import WNGeometryAmalgamGrammar

/-! Taking a singleton right quotient of a bounded-value binary parse
only adds translated node values for the branch meeting the last letter. -/
namespace WellNestedWordProblem.Geometry.AmalgamGrammar
variable {G T U : Type} [Group G]

def popPool (S:List G) (b:G) := S++S.map (fun p => p*b⁻¹)

theorem Tiled.pop {ev:T→G} {S:List G} {w:List T} (d:Tiled ev S w) (t:T) (v:List T) (eq:w=v++[t]) :
    Tiled ev (popPool S (ev t)) v := by
  classical
  have incl (x) (h:x∈S) : x∈popPool S (ev t) := List.mem_append_left _ h
  have oneLess (xs:List T) (h:value ev (xs++[t])∈S) : value ev xs∈popPool S (ev t) := by
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,h,?_⟩
    simp
  induction d generalizing v with
  | empty _ => simp at eq
  | letter a h =>
    have size := congrArg List.length eq
    have nil : v=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append,List.length_cons,List.length_nil] at size; omega)
    subst v
    exact .empty (oneLess [] (by simpa [←eq] using (show value ev [a]∈S by simpa using h)))
  | @join l r h x y ih jh =>
    by_cases empty : r=[]
    · apply ih
      simpa [empty] using eq
    · let k := r.getLast empty
      have split : r=r.dropLast++[k] := (List.dropLast_append_getLast empty).symm
      have cat : (l++r.dropLast)++[k]=v++[t] := by simpa [List.append_assoc,←split] using eq
      have same := List.append_inj cat (by
        have z := congrArg List.length cat
        simp only [List.length_append,List.length_cons,List.length_nil] at z ⊢; omega)
      have kt : k=t := by simpa using same.2
      have target : l++r.dropLast=v := same.1
      have sr : r=r.dropLast++[t] := split.trans (by rw [kt])
      rw [←target]
      apply Tiled.join
      · apply oneLess
        simpa only [List.append_assoc,←sr] using h
      · exact x.mono incl
      · exact jh _ sr

theorem Tiled.map {ev:T→G} {fv:U→G} (f:T→U) (compatible:∀a,fv (f a)=ev a) {S:List G} {w}
    (d:Tiled ev S w) : Tiled fv S (w.map f) := by
  have vals (s:List T) : value fv (s.map f)=value ev s := by
    induction s with
    | nil => rfl
    | cons a s ih => simp [compatible,ih]
  induction d with
  | empty h => exact .empty h
  | letter a h => exact .letter (f a) (compatible a ▸ h)
  | @join u v h _ _ x y =>
    rw [List.map_append]
    exact .join (by simpa only [←List.map_append,vals] using h) x y

#print axioms Tiled.pop
end WellNestedWordProblem.Geometry.AmalgamGrammar
