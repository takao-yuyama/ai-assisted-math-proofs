import WNSurfaceGraphMultiTrim
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {X L H:Type} [Group L] [Group H]

noncomputable def merged (a:Lit X) (u v:Word X) (R:Rows X) := trim a.1 (u++v)::R.map (trim a.1)
def original (a:Lit X) (u v:Word X) (R:Rows X) := (a::u)::(flip a::v)::R
def Missing (a:Lit X) (u v:Word X) (R:Rows X) := ¬uses (u++v++R.flatten) a.1

theorem parts (a:Lit X) (u v:Word X) (R:Rows X) (h:Missing a u v R) :
    ¬uses u a.1 ∧ ¬uses v a.1 ∧ ∀r∈R,¬uses r a.1 := by
  simp only [Missing,uses_append,not_or] at h
  exact ⟨h.1.1,h.1.2,fun r hr ⟨s,hs⟩=>h.2 ⟨s,List.mem_flatten.mpr ⟨r,hr,hs⟩⟩⟩

theorem eliminated (a:Lit X) (u v:Word X) (R:Rows X) (h:Missing a u v R)
    (f:X→L) (ok:Fits (original a u v R) f) : Fits (merged a u v R) (f∘Subtype.val) := by
  obtain ⟨hu,hv,hr⟩ := parts a u v R h
  have one := ok (a::u) (by simp [original])
  have two := ok (flip a::v) (by simp [original])
  rw [val_cons] at one
  rw [val_cons,lit_flip] at two
  intro w hw
  rcases List.mem_cons.mp hw with rfl|other
  · rw [trim_value _ _ _ (by simpa [uses_append] using And.intro hu hv),val_append]
    have id : lit f a=(value f u)⁻¹ := mul_eq_one_iff_eq_inv.mp one
    simpa [id] using two
  · obtain ⟨r,rr,rfl⟩ := List.mem_map.mp other
    rw [trim_value _ _ _ (hr r rr)]
    exact ok r (by simp [original,rr])

theorem reinstated (a:Lit X) (u v:Word X) (R:Rows X) (h:Missing a u v R)
    (f:Other a.1→L) (ok:Fits (merged a u v R) f) : Fits (original a u v R) (recoverAssignment a u f) := by
  obtain ⟨hu,hv,hr⟩ := parts a u v R h
  let old:=recoverAssignment a u f
  have reads (w:Word X) (absent:¬uses w a.1) : value old w=value f (trim a.1 w) := by
    rw [←trim_value old _ _ absent,show old∘Subtype.val=f from away_assignment ..]
  intro w hw
  rcases List.mem_cons.mp hw with rfl|later
  · rw [val_cons,pivot_value,reads _ hu,inv_mul_cancel]
  rcases List.mem_cons.mp later with rfl|other
  · have joint:=ok (trim a.1 (u++v)) (by simp [merged])
    rw [trim_append,val_append] at joint
    rw [val_cons,lit_flip,pivot_value,inv_inv,reads _ hv]; exact joint
  · rw [reads _ (hr _ other)]
    exact ok _ (List.mem_cons_of_mem _ (List.mem_map_of_mem other))

theorem recovered (a:Lit X) (u v:Word X) (R:Rows X) (h:Missing a u v R) (f:X→L)
    (ok:Fits (original a u v R) f) : recoverAssignment a u (f∘Subtype.val)=f := by
  classical
  funext i; by_cases e:i=a.1
  · subst i
    have one := ok (a::u) (by simp [original])
    rw [val_cons] at one
    have eq := congrArg (signed a.2) (mul_eq_one_iff_eq_inv.mp one).symm
    simpa [recoverAssignment,trim_value _ _ _ (parts a u v R h).1,lit,signed_twice] using eq
  · simp [recoverAssignment,e]

theorem recover_map (k:L→*H) (a:Lit X) (u:Word X) (f:Other a.1→L) :
    k∘recoverAssignment a u f=recoverAssignment a u (k∘f) := by
  classical
  funext i; by_cases e:i=a.1 <;> cases b:a.2 <;> simp [recoverAssignment,e,val_map,signed,b]

noncomputable def removeSide (a:Lit X) (u v:Word X) (R:Rows X) (h:Missing a u v R) :
    MultiGroup (original a u v R)≃*MultiGroup (merged a u v R) := by
  let F:=original a u v R
  let N:=merged a u v R
  let r:=multiHom F (recoverAssignment a u (gen N)) (reinstated a u v R h _ (gen_fits N))
  let j:=multiHom N (gen F∘Subtype.val) (eliminated a u v R h _ (gen_fits F))
  have rgen : r∘gen F=recoverAssignment a u (gen N) := multi_gen ..
  have jgen : j∘gen N=gen F∘Subtype.val := multi_gen ..
  have left : j.comp r=MonoidHom.id _ := by
    apply PresentedGroup.ext; intro i
    change j ((r∘gen F) i)=gen F i
    rw [rgen]; change (j∘recoverAssignment a u (gen N)) i=gen F i
    rw [recover_map,jgen,recovered a u v R h _ (gen_fits F)]
  have right : r.comp j=MonoidHom.id _ := by
    apply PresentedGroup.ext; intro i
    change r ((j∘gen N) i)=gen N i
    rw [jgen]
    change (r∘gen F) i.val=gen N i
    rw [rgen]; exact congrFun (away_assignment a u (gen N)) i
  exact ⟨⟨r,j,DFunLike.congr_fun left,DFunLike.congr_fun right⟩,r.map_mul⟩

#print axioms removeSide
end WellNestedWordProblem.SurfaceGraph.Polygon
