import WNSurfaceOrientationSheets

namespace WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
variable {G H:Type} [Group G] [Group H]

theorem map_direct (f:G→*H) (w:List (G×G)) : f (direct w)=direct (w.map (pairMap f)) := by
  simp [direct,pairMap,map_list_prod,List.map_map,Function.comp_def]

theorem map_opposite (f:G→*H) (w:List (G×G)) : f (opposite w)=opposite (w.map (pairMap f)) := by
  simp [opposite,pairMap,map_list_prod,List.map_map,Function.comp_def]

theorem raw_direct (k:ℕ) : direct (List.ofFn (raw k))=(List.ofFn (fun i:Fin k=>side k (some i)^2)).prod := by
  simp [direct,List.map_ofFn,Function.comp_def,raw,pow_two,mul_assoc]

theorem raw_opposite (k:ℕ) : opposite (List.ofFn (raw k))=
    side k none*direct (List.ofFn (raw k))*(side k none)⁻¹ := by
  let t := side k none
  let f := (MulAut.conj t).toMonoidHom
  rw [raw_direct]
  change opposite _=f _
  rw [map_list_prod]
  simp [opposite,List.map_ofFn,Function.comp_def,raw,pow_two,f,t,mul_assoc,MulAut.conj_apply]

theorem raw_eq (k:ℕ) : direct (List.ofFn (raw k))=opposite (List.ofFn (raw k)) := by
  let t := side k none
  have h : t^2*direct (List.ofFn (raw k))=1 := by rw [raw_direct]; exact squares_side k
  have val : direct (List.ofFn (raw k))=(t^2)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [raw_opposite,val]
  change (t^2)⁻¹=t*(t^2)⁻¹*t⁻¹
  group

def frames (k:ℕ) := List.ofFn (liftPair k)
noncomputable def handles (k:ℕ) := tabulate k (attach 1 (frames k))

theorem handles_all (k:ℕ) : List.ofFn (handles k)=attach 1 (frames k) :=
  ofFn_tabulate _ (by simp [frames,attach_length])

private theorem frame_flat (k:ℕ) : (frames k).map (pairMap (evenPart k).subtype)=List.ofFn (raw k) := by
  rw [frames,List.map_ofFn]; rfl

theorem handle_rel (k:ℕ) : clashes (List.ofFn (handles k))=1 := by
  rw [handles_all,clash_eq]
  have eq : direct (frames k)=opposite (frames k) := by
    apply (evenPart k).subtype_injective
    rw [map_direct,map_opposite,frame_flat,raw_eq]
  simp [conj,eq]

noncomputable def orientationMap (k:ℕ) : SurfaceMCFG.Cayley.Vertex k→*evenPart k := orientHom _ (handle_rel k)
noncomputable def cover (k:ℕ) : SurfaceMCFG.Cayley.Vertex k→*Square k := (evenPart k).subtype.comp (orientationMap k)

theorem handle_source (k:ℕ) (i:Fin k) : pairMap (recover k) (handles k i)=(SurfaceMCFG.Cayley.standard (.inl i),SurfaceMCFG.Cayley.standard (.inr i)) := by
  have all : (List.ofFn (handles k)).map (pairMap (recover k))=standardPairs k := by
    rw [handles_all,map_attach,map_one,frames,List.map_ofFn]
    have eq : (pairMap (recover k))∘liftPair k=decoded k := funext (recover_pair k)
    rw [eq,decoded_all,coordList,attach_detach]
  rw [List.map_ofFn] at all
  exact congrFun (List.ofFn_injective all) i

theorem left_inverse (k:ℕ) : (recover k).comp (orientationMap k)=MonoidHom.id (SurfaceMCFG.Cayley.Vertex k) := by
  apply ext_standard
  intro axis
  change recover k (orientHom _ _ (SurfaceMCFG.Cayley.standard axis))=SurfaceMCFG.Cayley.standard axis
  rw [orient_value]
  cases axis with
  | inl i => exact congrArg Prod.fst (handle_source k i)
  | inr i => exact congrArg Prod.snd (handle_source k i)

theorem injective (k:ℕ) : Function.Injective (cover k) := by
  apply (evenPart k).subtype_injective.comp
  intro x y same
  have inv := fun z : SurfaceMCFG.Cayley.Vertex k=>DFunLike.congr_fun (left_inverse k) z
  exact (inv x).symm.trans ((congrArg (recover k) same).trans (inv y))

#print axioms injective
end WellNestedWordProblem.SurfaceOrientation
