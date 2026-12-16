import WNSurfaceGraphMultiTietze
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {X L:Type} [Group L]

theorem fits_cons (x:Word X) (R:Rows X) (f:X→L) : Fits (x::R) f ↔ value f x=1 ∧ Fits R f :=
  ⟨fun h=>⟨h x List.mem_cons_self,fun w hw=>h w (List.mem_cons_of_mem _ hw)⟩,fun h w hw=>by
    rcases List.mem_cons.mp hw with rfl|tail; exact h.1; exact h.2 w tail⟩

theorem fits_perm {F R:Rows X} (p:F.Perm R) (f:X→L) : Fits F f ↔ Fits R f :=
  ⟨fun h w hw=>h w (p.mem_iff.mpr hw),fun h w hw=>h w (p.mem_iff.mp hw)⟩

theorem rotation (a:Lit X) (l r:Word X) (f:X→L) :
    value f (l++a::r)=1 ↔ value f (a::(r++l))=1 := by
  rw [show a::(r++l)=(a::r)++l from rfl,val_append,val_append,mul_eq_one_comm]

theorem shrink (x:Word X) (F:Rows X) (h:Quadratic (x::F).flatten)
    (touch:∃a∈x,flip a∈F.flatten) :
    ∃k:X,∃N:Rows (Other k),N.length<(x::F).length ∧ Quadratic N.flatten ∧ Nonempty (MultiGroup (x::F)≃*MultiGroup N) := by
  obtain ⟨a,inside,opposite⟩ := touch
  obtain ⟨y,member,outside⟩ := List.mem_flatten.mp opposite
  obtain ⟨A,B,rfl⟩ := List.append_of_mem member
  obtain ⟨l,r,rfl⟩ := List.append_of_mem inside
  obtain ⟨d,s,rfl⟩ := List.append_of_mem outside
  let R:=A++B
  let u:=r++l
  let v:=s++d
  let old:Rows X:=(l++a::r)::(A++(d++flip a::s)::B)
  let sorted:Rows X:=(l++a::r)::(d++flip a::s)::R
  have perm : old.Perm sorted := List.perm_middle.cons _
  have reorder : sorted.flatten.Perm (original a u v R).flatten :=
    (List.perm_append_comm (l₁:=l) (l₂:=a::r)).append
      ((List.perm_append_comm (l₁:=d) (l₂:=flip a::s)).append (List.Perm.refl R.flatten))
  have body : (original a u v R).flatten.Perm (a::flip a::((u++v)++R.flatten)) := by
    simpa [original,List.append_assoc] using
      (List.perm_middle (l₁:=u) (l₂:=v++R.flatten) (a:=flip a)).cons a
  have after := remove_pair (h.perm (perm.flatten.trans (reorder.trans body)))
  have absent:Missing a u v R := after.2
  have small : Quadratic (merged a u v R).flatten := by
    change Quadratic (trim a.1 (u++v)++(R.map (trim a.1)).flatten)
    rw [trim_rows,←trim_append]; exact trim_quadratic _ _ after.1 after.2
  refine ⟨a.1,merged a u v R,?_,small,⟨(samePresentation old _ (fun f=>?_)).trans (removeSide a u v R absent)⟩⟩
  · simp [merged,R]
  · rw [fits_perm perm]
    change Fits ((l++a::r)::(d++flip a::s)::R) f ↔ Fits ((a::u)::(flip a::v)::R) f
    simp only [fits_cons,u,v,rotation]

#print axioms shrink
end WellNestedWordProblem.SurfaceGraph.Polygon
