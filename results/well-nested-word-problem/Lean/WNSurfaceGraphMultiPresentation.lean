import WNSurfaceGraphPolygonRetract
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {X Y L:Type} [Group L]

abbrev Rows (X:Type) := List (Word X)
def Relators (F:Rows X) : Set (FreeGroup X) := {z | ∃w∈F,value FreeGroup.of w=z}
abbrev MultiGroup (F:Rows X) := PresentedGroup (Relators F)
def gen (F:Rows X) : X→MultiGroup F := PresentedGroup.of
def Fits (F:Rows X) (a:X→L) := ∀w∈F,value a w=1

theorem gen_fits (F:Rows X) : Fits F (gen F) := by
  intro w hw
  exact (val_map (PresentedGroup.mk (Relators F)) FreeGroup.of w).trans (PresentedGroup.one_of_mem ⟨w,hw,rfl⟩)

noncomputable def multiHom (F:Rows X) (a:X→L) (valid:Fits F a) : MultiGroup F→*L :=
  PresentedGroup.toGroup (f:=a) (fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    rw [←val_map]
    have eq : (FreeGroup.lift a)∘FreeGroup.of=a := by funext _; simp
    rw [eq]; exact valid w hw)

theorem multi_gen (F:Rows X) (a:X→L) (h:Fits F a) : multiHom F a h ∘ gen F=a :=
  funext (fun _=>PresentedGroup.toGroup.of ..)

noncomputable def samePresentation (F N:Rows X) (same:∀{L:Type} [Group L] (a:X→L),Fits F a ↔ Fits N a) :
    MultiGroup F ≃* MultiGroup N := by
  let f := multiHom F (gen N) ((same _).mpr (gen_fits N))
  let k := multiHom N (gen F) ((same _).mp (gen_fits F))
  have left : k.comp f=MonoidHom.id _ := PresentedGroup.ext (fun i=>by
    change k (f (gen F i))=gen F i
    rw [show f (gen F i)=gen N i from congrFun (multi_gen ..) i]
    exact congrFun (multi_gen ..) i)
  have right : f.comp k=MonoidHom.id _ := PresentedGroup.ext (fun i=>by
    change f (k (gen N i))=gen N i
    rw [show k (gen N i)=gen F i from congrFun (multi_gen ..) i]
    exact congrFun (multi_gen ..) i)
  exact ⟨⟨f,k,DFunLike.congr_fun left,DFunLike.congr_fun right⟩,f.map_mul⟩

noncomputable def emptyFree (X:Type) : FreeGroup X≃*MultiGroup ([]:Rows X) := by
  let f := FreeGroup.lift (gen ([]:Rows X))
  let k := multiHom ([]:Rows X) FreeGroup.of (fun _ h=>by simp at h)
  have left : k.comp f=MonoidHom.id _ := FreeGroup.ext_hom _ _ (fun i=>by
    change k (FreeGroup.lift (gen ([]:Rows X)) (FreeGroup.of i))=FreeGroup.of i; rw [FreeGroup.lift_apply_of]
    exact congrFun (multi_gen ..) i)
  have right : f.comp k=MonoidHom.id _ := PresentedGroup.ext (fun i=>by
    change f (k (gen ([]:Rows X) i))=gen _ i
    rw [show k (gen ([]:Rows X) i)=FreeGroup.of i from congrFun (multi_gen ..) i]
    simp [f])
  exact ⟨⟨f,k,DFunLike.congr_fun left,DFunLike.congr_fun right⟩,f.map_mul⟩

def rename (f:X→Y) (w:Word X) : Word Y := w.map (fun a=>(f a.1,a.2))
theorem rename_value (f:X→Y) (a:Y→L) (w:Word X) : value a (rename f w)=value (a∘f) w := by
  simp [rename,value,lit,Function.comp_def]; rfl
theorem rename_inj (f:X→Y) (inj:Function.Injective f) : Function.Injective (fun p:Lit X=>(f p.1,p.2)) :=
  fun _ _ eq=>Prod.ext (inj (congrArg Prod.fst eq)) (congrArg (fun q:Lit Y=>q.2) eq)

def narrow (A:Set X) (w:Word X) (inside:∀x∈w,x.1∈A) : Word A :=
  w.attach.map (fun s=>(⟨s.val.1,inside _ s.property⟩,s.val.2))

theorem broaden (A:Set X) (w:Word X) (inside:∀x∈w,x.1∈A) : rename Subtype.val (narrow A w inside)=w := by
  simp [rename,narrow,Function.comp_def]; simpa using (List.attach_map_val (l:=w) (f:=id))

theorem narrow_quadratic (A:Set X) (w:Word X) (inside:∀x∈w,x.1∈A) (h:Quadratic w) : Quadratic (narrow A w inside) := by
  let v:=narrow A w inside
  let f (p:Lit A) : Lit X:=(p.1.val,p.2)
  have eq : v.map f=w := broaden A w inside
  change Quadratic v
  refine ⟨List.Nodup.of_map f (eq.symm ▸ h.simple),?_⟩
  intro a ha
  have flipmem := h.paired (f a) (eq ▸ List.mem_map_of_mem ha)
  rw [←eq,List.mem_map] at flipmem
  obtain ⟨s,hs,hit⟩ := flipmem
  have id:s=flip a := rename_inj Subtype.val Subtype.val_injective hit
  exact id ▸ hs

#print axioms samePresentation
end WellNestedWordProblem.SurfaceGraph.Polygon
