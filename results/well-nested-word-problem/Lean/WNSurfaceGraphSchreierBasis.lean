import WNSurfaceGraphSchreierLabels
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Spanning RegularWreathProduct
variable {X Q:Type} [Group Q] (π:FreeGroup X→*Q) (t:Tree π) (root:t.tree.root=1)

abbrev Name (t:Tree π) := {e:Edge Q X // ¬inTree t e}
noncomputable def symbol (e:Edge Q X) : FreeGroup (Name π t) := by
  classical
  exact if h:inTree t e then 1 else FreeGroup.of ⟨e,h⟩

noncomputable def edgeLoop (e:Edge Q X) : π.ker :=
  ⟨reduced t generator e,by
    change π (path π t (src e)*generator e*(path π t (dst π e))⁻¹)=1
    rw [map_mul,map_mul,map_inv,path_image π t root,path_image π t root,inv_inv]
    change (src e)⁻¹*π (generator e)*((π (generator e))⁻¹*src e)=1
    group⟩

noncomputable def encode : FreeGroup (Name π t)→*π.ker := FreeGroup.lift (fun e=>edgeLoop π t root e.val)
noncomputable def decode : π.ker→*FreeGroup (Name π t) := readLoop π (symbol π t)

theorem encode_symbol (e:Edge Q X) : encode π t root (symbol π t e)=edgeLoop π t root e := by
  classical
  by_cases h:inTree t e
  · rw [symbol,dite_eq_left h,map_one]; apply Subtype.ext
    exact (spanning_one t generator e h).symm
  · simp [symbol,h,encode]

theorem decode_edge (e:Edge Q X) : decode π t (edgeLoop π t root e)=symbol π t e := by
  have quiet := quiet_path π t root (symbol π t) (fun a h=>by simp [symbol,h])
  have close : (edgeLoop π t root e).val*path π t (dst π e)=path π t (src e)*generator e := by
    change (path π t (src e)*generator e*(path π t (dst π e))⁻¹)*path π t (dst π e)=_
    group
  have matchUp := congrArg (fun g:FreeGroup X=>(travel π (symbol π t) g).left 1) close
  rw [travel_step,path_image π t root,inv_inv,quiet,one_mul] at matchUp
  have loop := (edgeLoop π t root e).property
  change π _=1 at loop
  rw [map_mul,RegularWreathProduct.mul_left,Pi.mul_apply,travel_right,loop,inv_one,one_mul,quiet,mul_one] at matchUp
  exact matchUp

theorem decode_encode : (decode π t).comp (encode π t root)=MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro e
  simp [encode,decode_edge,symbol,e.property]

theorem encode_decode (g:π.ker) : encode π t root (decode π t g)=g := by
  let k := π.ker.subtype.comp (encode π t root)
  have same : travel π (k∘symbol π t)=taut π (path π t) := by
    apply FreeGroup.ext_hom
    intro x
    apply RegularWreathProduct.ext
    · funext q
      simp only [travel,FreeGroup.lift_apply_of]
      exact congrArg Subtype.val (encode_symbol π t root (q,x))
    · simp [travel,taut]
  have calcValue := changeLabels π (symbol π t) k g.val 1
  rw [same] at calcValue
  have start : path π t 1=1 := root ▸ path_root π t
  have stop : π g.val=1 := g.property
  apply Subtype.ext
  change k ((travel π (symbol π t) g.val).left 1)=g.val
  simpa [taut,start,stop] using calcValue.symm

/-- The kernel has the explicit basis indexed by positively oriented
physical edges of the cover outside the selected spanning tree. -/
noncomputable def basis : FreeGroup (Name π t)≃*π.ker :=
  ⟨⟨encode π t root,decode π t,DFunLike.congr_fun (decode_encode π t root),encode_decode π t root⟩,(encode π t root).map_mul⟩

#print axioms basis
end WellNestedWordProblem.SurfaceGraph.Schreier
