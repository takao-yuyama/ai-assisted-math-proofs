import WNSurfaceGraphMultiTietze
import WNSurfaceGraphMultiIsolated
import WNSurfaceGraphPolygonRetract
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {X H:Type} [Group H]

def Conjugate (u v:H) := ∃s:H,u=s*v*s⁻¹

theorem conjugate_rotate (f:X→H) (l r:Word X) : Conjugate (value f (l++r)) (value f (r++l)) :=
  ⟨value f l,by rw [val_append,val_append]; group⟩

theorem conjugate_trans {u v w:H} (h:Conjugate u v) (k:Conjugate v w) : Conjugate u w := by
  obtain ⟨s,rfl⟩:=h; obtain ⟨t,rfl⟩:=k; exact ⟨s*t,by group⟩

/-- Reversing the elimination of a common side permits two prescribed
boundary conjugacy classes whose product is the class of the merged boundary. -/
theorem split_classes (a:Lit X) (u v:Word X) (R:Rows X) (missing:Missing a u v R)
    (f:Other a.1→H) (c d:H) (h:Conjugate (value f (trim a.1 (u++v))) (c*d)) :
    ∃g:X→H,g∘Subtype.val=f ∧ Conjugate (value g (a::u)) c ∧ Conjugate (value g (flip a::v)) d ∧
      ∀w∈R,value g w=value f (trim a.1 w) := by
  classical
  obtain ⟨hu,hv,hr⟩:=parts a u v R missing
  obtain ⟨s,relation⟩:=h
  let U:=value f (trim a.1 u)
  let V:=value f (trim a.1 v)
  have joint : U*V=s*(c*d)*s⁻¹ := by simpa [U,V,trim_append] using relation
  let x:=U⁻¹*(s*c*s⁻¹)
  let g (i:X) := if e:i=a.1 then signed a.2 x else f ⟨i,e⟩
  have keep : g∘Subtype.val=f := by funext j; simp [g,j.property]
  have rest (w:Word X) (no:¬uses w a.1) : value g w=value f (trim a.1 w) := by rw [←trim_value g _ _ no,keep]
  have side : lit g a=x := by simp [lit,g,signed_twice]
  refine ⟨g,keep,⟨U⁻¹*s,?_⟩,⟨s,?_⟩,fun w hw=>rest w (hr w hw)⟩
  · rw [val_cons,side,rest u hu]; change U⁻¹*(s*c*s⁻¹)*U=(U⁻¹*s)*c*(U⁻¹*s)⁻¹; group
  · rw [val_cons,lit_flip,side,rest v hv]
    change (U⁻¹*(s*c*s⁻¹))⁻¹*V=s*d*s⁻¹
    calc _=(s*c*s⁻¹)⁻¹*(U*V) := by group
         _=_ := by rw [joint]; group

/-- If the merged relator of just two boundary components is trivial in
the free group, their original boundary elements are inverse-conjugate. -/
theorem annular_pair (a:Lit X) (u v:Word X) (missing:Missing a u v [])
    (trivial:value FreeGroup.of (trim a.1 (u++v))=1) :
    Conjugate (value FreeGroup.of (flip a::v)) (value FreeGroup.of (a::u))⁻¹ := by
  obtain ⟨hu,hv,_⟩:=parts a u v [] missing
  have eq:=erased (trim a.1 (u++v)) trivial (FreeGroup.of∘Subtype.val)
  rw [trim_value _ _ _ (by simpa [uses_append] using And.intro hu hv),val_append] at eq
  have iv : value FreeGroup.of v=(value FreeGroup.of u)⁻¹ := eq_inv_of_mul_eq_one_left (mul_eq_one_comm.mp eq)
  refine ⟨(lit FreeGroup.of a)⁻¹,?_⟩
  rw [val_cons,val_cons,lit_flip,iv]; group

/-- Every nontrivial orientable quadratic word realizes every single
commutator, in every target group. -/
theorem arbitrary_handle (w:Word X) (h:Quadratic w) (essential:value FreeGroup.of w≠1) (c d:H) :
    ∃f:X→H,value f w=cross c d := by
  classical
  let n:=normalForm w h
  have p:n.pairs≠[] := fun nil=>essential (by rw [n.correct,nil,hnil])
  let z (i:Fin n.pairs.length) := if i.val=0 then (c,d) else (1,1)
  let f:=paint n.pairs z
  refine ⟨n.change.sub.symm f,?_⟩
  rw [n.correct,n.change.sub.apply_symm_apply]
  change clashes (n.pairs.map _)=_
  rw [←sample,painted n.pairs n.simple z]
  have first (k:ℕ) (pos:k≠0) : clashes (List.ofFn (fun i:Fin k=>if i.val=0 then (c,d) else (1,1)))=cross c d := by
    cases k with
    | zero=>exact (pos rfl).elim
    | succ k=>simp [List.ofFn_succ,clashes,cross,Function.comp_def]
  exact first _ (fun h=>p (List.length_eq_zero_iff.mp h))

#print axioms split_classes
#print axioms arbitrary_handle
end WellNestedWordProblem.SurfaceGraph.Polygon
