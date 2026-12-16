import WNSurfaceGraphBoundaryTables
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {G X H:Type} [Group G] [Group H]

theorem rotated_attains (r:G→H→Prop) (stable:∀s u v,r s v → Conjugate u v → r s u)
    (p:List G) (f:X→H) (l t:Word X) :
    Attains r p (value f (l++t)) ↔ Attains r p (value f (t++l)) :=
  ⟨fun h=>attains_conjugate _ stable _ h (conjugate_rotate f t l),
   fun h=>attains_conjugate _ stable _ h (conjugate_rotate f l t)⟩

structure Equivalent (L R:Chart X G) : Prop where
  quad : (raw L).Perm (raw R)
  count : L.length=R.length
  input : ∀(d:Grade G) (f:X→G),Input d f L ↔ Input d f R
  solved : ∀d:Grade G,Solved d L ↔ Solved d R

theorem perm_chart (L R:Chart X G) (p:L.Perm R) : Equivalent L R where
  quad := (p.map Prod.fst).flatten
  count := p.length_eq
  input _ _ := ⟨fun h z hz=>h z (p.mem_iff.mpr hz),fun h z hz=>h z (p.mem_iff.mp hz)⟩
  solved _ := by
    constructor <;> rintro ⟨Q,_,_,f,h⟩
    · exact ⟨Q,inferInstance,inferInstance,f,fun z hz=>h z (p.mem_iff.mpr hz)⟩
    · exact ⟨Q,inferInstance,inferInstance,f,fun z hz=>h z (p.mem_iff.mp hz)⟩

theorem rotate_chart (l t:Word X) (p:List G) (R:Chart X G) : Equivalent ((l++t,p)::R) ((t++l,p)::R) where
  quad := (List.perm_append_comm).append (List.Perm.refl (raw R))
  count := rfl
  input d f := by
    have h:=rotated_attains _ ambient_conjugate p f l t
    simp only [Input,List.mem_cons,forall_eq_or_imp]; exact and_congr (and_congr_right fun _=>h) Iff.rfl
  solved d := by
    have aux {Q:Type} [Group Q] (f:X→Q) :=
      rotated_attains (Graded d.size) (fun s _ _ h e=>graded_conjugate d.size s h e) p f l t
    constructor <;> rintro ⟨Q,_,_,f,h⟩ <;> refine ⟨Q,inferInstance,inferInstance,f,?_⟩
    · simp only [List.mem_cons,forall_eq_or_imp] at h ⊢; exact ⟨(aux f).mp h.1,h.2⟩
    · simp only [List.mem_cons,forall_eq_or_imp] at h ⊢; exact ⟨(aux f).mpr h.1,h.2⟩

theorem Equivalent.trans {L M R:Chart X G} (h:Equivalent L M) (k:Equivalent M R) : Equivalent L R :=
  ⟨h.quad.trans k.quad,h.count.trans k.count,fun d f=>(h.input d f).trans (k.input d f),
    fun d=>(h.solved d).trans (k.solved d)⟩

def commonRows (a:Lit X) (u v:Word X) (p q:List G) (R:Chart X G) : Chart X G :=
  (a::u,p)::(flip a::v,q)::R

def joinedRows (u v:Word X) (p q:List G) (R:Chart X G) : Chart X G := (u++v,p++q)::R

theorem cut_shape (a:Lit X) (u v:Word X) (p q:List G) (R:Chart X G)
    (h:Quadratic (raw (commonRows a u v p q R))) :
    Quadratic (raw (joinedRows u v p q R)) ∧ Missing a u v (sheets R) := by
  have perm : (raw (commonRows a u v p q R)).Perm (a::flip a::((u++v)++raw R)) := by
    simpa [commonRows,raw,sheets,List.append_assoc] using
      (List.perm_middle (l₁:=u) (l₂:=v++raw R) (a:=flip a)).cons a
  exact remove_pair (h.perm perm)

theorem cut_input (d:Grade G) (f:X→G) (a:Lit X) (u v:Word X) (p q:List G) (R:Chart X G)
    (old:Input d f (commonRows a u v p q R)) : Input d f (joinedRows u v p q R) := by
  have first:=old (a::u,p) (by simp [commonRows]); have second:=old (flip a::v,q) (by simp [commonRows])
  intro row h
  rcases List.mem_cons.mp h with rfl|rest
  · refine ⟨fun z hz=> (List.mem_append.mp hz).elim (first.1 z) (second.1 z),?_⟩
    apply (attains_append _ p q _).mpr
    let U:=value f u
    refine ⟨U*value f (a::u)*U⁻¹,value f (flip a::v),
      attains_conjugate _ ambient_conjugate _ first.2 ⟨U,rfl⟩,second.2,?_⟩
    simp only [U,val_append,val_cons,lit_flip]; group
  · exact old _ (by simp [commonRows,rest])

theorem cut_solution (d:Grade G) (a:Lit X) (u v:Word X) (p q:List G) (R:Chart X G)
    (no:Missing a u v (sheets R)) (small:Solved d (joinedRows u v p q R)) : Solved d (commonRows a u v p q R) := by
  obtain ⟨Q,_,_,f,all⟩:=small
  have merged:=all (u++v,p++q) (by simp [joinedRows])
  obtain ⟨c,e,hc,he,eq⟩:=(attains_append _ p q _).mp merged
  obtain ⟨hu,hv,hr⟩:=parts a u v _ no
  have sum : ¬uses (u++v) a.1 := by simpa [uses_append] using And.intro hu hv
  have hit : Conjugate (value (f∘Subtype.val) (trim a.1 (u++v))) (c*e) := by
    rw [trim_value _ _ _ sum,eq]; exact ⟨1,by simp⟩
  obtain ⟨g,_,h1,h2,keep⟩:=split_classes a u v (sheets R) no (f∘Subtype.val) c e hit
  have stable:=fun (s:G) (x y:Q) (h:Graded d.size s y) (t:Conjugate x y)=>graded_conjugate d.size s h t
  refine ⟨Q,inferInstance,inferInstance,g,?_⟩
  intro row h
  rcases List.mem_cons.mp h with rfl|h
  · exact attains_conjugate _ stable p hc h1
  rcases List.mem_cons.mp h with rfl|r
  · exact attains_conjugate _ stable q he h2
  · have mem : row.1∈sheets R := List.mem_map.mpr ⟨row,r,rfl⟩
    rw [keep _ mem,trim_value _ _ _ (hr _ mem)]
    exact all row (by simp [joinedRows,r])

#print axioms cut_solution
end WellNestedWordProblem.SurfaceGraph.Polygon
