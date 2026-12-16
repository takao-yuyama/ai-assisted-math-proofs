import WNBassExtension

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
open WNPlane.FreeFactors (Fix)
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} (d:Domain a)

noncomputable def stepValue (e:Edge t) := (coord d e.src)⁻¹*coord d e.dst

theorem step_move (g:G) (e:Edge t) : stepValue d (a.onEdge g e)=
    defect d g e.src*stepValue d e*(defect d g e.dst)⁻¹ := by
  simp only [stepValue,defect,Action.onEdge,mul_inv_rev,inv_inv]
  group

theorem step_rev (e:Edge t) : stepValue d e.rev=(stepValue d e)⁻¹ := by simp [stepValue,Edge.rev]

theorem generates (H:Subgroup G) (hv:∀q:Orbit a,∀x:Fix a (d.point q),(x:G)∈H)
    (he:∀q:EdgeClass a,¬Internal d q → generator d q∈H) : H=⊤ := by
  have allE (q:EdgeClass a) : generator d q∈H := by
    by_cases h:Internal d q
    · rw [generator_internal h]; exact H.one_mem
    · exact he q h
  have vert (g:G) (x:V) : defect d g x∈H := hv _ ⟨_,defect_fixes d g x⟩
  have step (e:Edge t) : stepValue d e∈H := by
    obtain ⟨q,g,b,rfl⟩ := presented d e
    have one : stepValue d (representative d q)∈H := allE q
    have moved : stepValue d (a.onEdge g (representative d q))∈H := by
      rw [step_move]; exact H.mul_mem (H.mul_mem (vert ..) one) (H.inv_mem (vert ..))
    cases b with
    | false => change stepValue d (a.onEdge g (representative d q)).rev∈H; rw [step_rev]; exact H.inv_mem moved
    | true => exact moved
  have root : coord d t.root=1 := by simpa only [d.start] using coord_point d (orbitOf a t.root)
  have walk (v:V) : coord d v∈H := by
    induction v using (measure t.height).wf.induction with
    | h v ih =>
     by_cases isRoot:v=t.root
     · rw [isRoot,root]; exact H.one_mem
     · let e:Edge t := ⟨t.parent v,v,Or.inr ⟨isRoot,rfl⟩⟩
       have first := ih (t.parent v) (show t.height (t.parent v)<t.height v from by have := t.lower v isRoot; omega)
       have last := H.mul_mem first (step e)
       simpa only [stepValue,e,mul_inv_cancel_left] using last
  apply top_unique
  intro g _
  have mem := H.mul_mem (walk (a.act g t.root)) (vert g t.root)
  simpa [defect,root,mul_assoc] using mem

theorem ext_maps (P Q:G→*Z) (hv:∀q:Orbit a,∀x:Fix a (d.point q),P x=Q x)
    (he:∀q:EdgeClass a,¬Internal d q→P (generator d q)=Q (generator d q)) : P=Q := by
  have e := generates d (P.eqLocus Q) hv he
  ext x
  exact (show x∈P.eqLocus Q from e ▸ Subgroup.mem_top x)

#print axioms generates
#print axioms ext_maps
end WellNestedWordProblem.BassSerre
