import WellNestedWordProblem.RelativeSurfaceMaps.RelativeElimination

namespace WellNestedWordProblem.SurfaceGraph.Polygon.Open
variable {X:Type} (a:Lit X) (u:Word X)

theorem subst_append (l r:Word X):substWord a u (l++r)=substWord a u l++substWord a u r:=by
  simp [substWord]

theorem subst_rows (F:Rows X):(newRows a u F).flatten=substWord a u F.flatten:=by
  induction F with
  | nil=>rfl
  | cons r F ih=>simp [newRows,subst_append,←ih]

theorem subst_away (w:Word X) (h:¬uses w a.1):substWord a u w=trim a.1 w:=by
  classical
  induction w with
  | nil=>rfl
  | cons s w ih=>
    have first:s.1≠a.1:=fun e=>h (e ▸ uses_mem (s:=s) List.mem_cons_self)
    have rest:¬uses w a.1:=fun ⟨b,hb⟩=>h ⟨b,List.mem_cons_of_mem _ hb⟩
    change replaceLetter a u s++substWord a u w=_
    rw [ih rest]
    simp [replaceLetter,trim,first]

theorem subst_opposite:replaceLetter a u (flip a)=trim a.1 u:=by
  rcases a with ⟨p,b⟩;cases b <;> simp [replaceLetter,flip]

/-- Sewing replaces the other occurrence of the side by the rest of its
polygon. The resulting marked and filled rows remain jointly quadratic. -/
theorem crossing (s:Word X) (quad:Quadratic ((a::u)++s)) (touch:flip a∈s):
    ¬uses u a.1 ∧ Quadratic (substWord a u s):=by
  obtain ⟨l,r,rfl⟩:=List.append_of_mem touch
  let F:=u++l
  have reorder:((a::u)++(l++flip a::r)).Perm (a::flip a::(u++l++r)):=by
    simpa only [F,List.cons_append,List.append_assoc] using (List.perm_middle (l₁:=F) (l₂:=r) (a:=flip a)).cons a
  obtain ⟨q,h⟩:=remove_pair (quad.perm reorder)
  have away:¬uses u a.1 ∧ ¬uses l a.1 ∧ ¬uses r a.1:=by simpa [uses_append,not_or,and_assoc] using h
  refine ⟨away.1,?_⟩
  rw [subst_append,subst_away a u l away.2.1]
  change Quadratic (trim a.1 l++(replaceLetter a u (flip a)++substWord a u r))
  rw [subst_opposite,subst_away a u r away.2.2,←trim_append,←trim_append]
  have perm:(u++l++r).Perm (l++(u++r)):=by
    simpa [List.append_assoc] using ((List.perm_append_comm (l₁:=u) (l₂:=l)).append (List.Perm.refl r))
  exact trim_quadratic _ _ (q.perm perm) (by simpa [uses_append,not_or] using And.intro away.2.1 (And.intro away.1 away.2.2))

#print axioms crossing
end WellNestedWordProblem.SurfaceGraph.Polygon.Open
