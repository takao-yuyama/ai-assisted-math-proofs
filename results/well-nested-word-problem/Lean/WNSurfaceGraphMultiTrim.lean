import WNSurfaceGraphMultiPresentation
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {X L:Type} [Group L]

abbrev Other (k:X) := {i:X // i≠k}
noncomputable def trim (k:X) (w:Word X) : Word (Other k) := by
  classical
  exact w.flatMap (fun a=>if h:a.1=k then [] else [(⟨a.1,h⟩,a.2)])

theorem trim_append (k:X) (u v:Word X) : trim k (u++v)=trim k u++trim k v := by simp [trim]
theorem trim_rows (k:X) (F:Rows X) : (F.map (trim k)).flatten=trim k F.flatten := by
  induction F with | nil=>rfl | cons a F ih=>simp [ih,trim_append]

theorem recover (k:X) (w:Word X) (absent:¬uses w k) : rename Subtype.val (trim k w)=w := by
  classical
  induction w with
  | nil=>rfl
  | cons a w ih=>
    have fresh:a.1≠k := fun eq=>absent (eq ▸ uses_mem (s:=a) List.mem_cons_self)
    have away:¬uses w k := fun ⟨s,mem⟩=>absent ⟨s,List.mem_cons_of_mem _ mem⟩
    have eq := ih away
    simpa [rename,trim,fresh] using eq

theorem trim_value (a:X→L) (k:X) (w:Word X) (away:¬uses w k) :
    value (a∘Subtype.val) (trim k w)=value a w :=
  (rename_value Subtype.val a (trim k w)).symm.trans (congrArg (value a) (recover k w away))

theorem trim_quadratic (k:X) (w:Word X) (h:Quadratic w) (away:¬uses w k) : Quadratic (trim k w) := by
  let v:=trim k w
  let f (p:Lit (Other k)) : Lit X:=(p.1.val,p.2)
  have eq : v.map f=w := recover k w away
  change Quadratic v
  refine ⟨List.Nodup.of_map f (eq.symm ▸ h.simple),?_⟩
  intro a ha
  have flipmem := h.paired (f a) (eq ▸ List.mem_map_of_mem ha)
  rw [←eq,List.mem_map] at flipmem
  obtain ⟨s,hs,hit⟩ := flipmem
  have id:s=flip a := rename_inj Subtype.val Subtype.val_injective hit
  exact id ▸ hs

noncomputable def recoverAssignment (a:Lit X) (u:Word X) (f:Other a.1→L) (i:X) : L := by
  classical
  exact if h:i=a.1 then signed a.2 (value f (trim a.1 u))⁻¹ else f ⟨i,h⟩

theorem away_assignment (a:Lit X) (u:Word X) (f:Other a.1→L) :
    recoverAssignment a u f∘Subtype.val=f := by funext i; simp [recoverAssignment,i.property]

theorem pivot_value (a:Lit X) (u:Word X) (f:Other a.1→L) :
    lit (recoverAssignment a u f) a=(value f (trim a.1 u))⁻¹ := by
  classical
  simp [lit,recoverAssignment,signed_twice]

end WellNestedWordProblem.SurfaceGraph.Polygon
