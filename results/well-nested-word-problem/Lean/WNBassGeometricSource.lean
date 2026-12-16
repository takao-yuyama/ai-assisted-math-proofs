import WNBassOrientableSurfaceMaps
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] {A:BassSerre.CyclicVertex.CylinderAtlas G} {l:A.Old}
inductive Source (A:BassSerre.CyclicVertex.CylinderAtlas G) (l:A.Old) : Type 1 where
  | orient (g b:ℕ) (K:Type) [grp:Group K] (m:Model K g (b+1)) (map:PeripheralData A l m.generators.boundary)
  | cross (r b:ℕ) (map:PeripheralData A l (fun j:Crosscap.Faces b=>value FreeGroup.of (Crosscap.rims (r+1) b j)))
def Source.J (P:Source A l):Type:=by
  cases P with
  | orient g b K m f=>exact Fin (b+1)
  | cross r b f=>exact Crosscap.Faces b
instance instFintypeJ (P:Source A l):Fintype P.J:=by cases P <;> dsimp [Source.J] <;> infer_instance
def Source.port (P:Source A l):P.J→BassSerre.CyclicVertex.Ports A.d l.val:=by cases P with | orient _ _ _ _ f=>exact f.port | cross _ _ f=>exact f.port
def Source.degree (P:Source A l):P.J→ℕ:=by cases P with | orient _ _ _ _ f=>exact f.degree | cross _ _ f=>exact f.degree

structure Sheets (P:Source A l) where
  V:Type
  [finite:Fintype V]
  chart:V→Chart A l
  ends:P.J×Bool≃(v:V)×(chart v).J
  whereAt:∀x,(chart (ends x).1).port (ends x).2=P.port x.1
  weight:∀x,(chart (ends x).1).degree (ends x).2=P.degree x.1
attribute [instance] Sheets.finite
private def side : Bool≃Crosscap.Side where
  toFun | true=>.front | false=>.rear
  invFun | .front=>true | .rear=>false
  left_inv b:=by cases b <;> rfl
  right_inv s:=by cases s <;> rfl
theorem Source.two_sheets (P:Source A l):Nonempty (Sheets P):=by
  cases P with
  | orient g b K m f=>
    obtain ⟨C,e,match_⟩:=from_orientable g b m f
    let names:(Fin (b+1)×Bool)≃(v:Bool)×C.J:=
      {toFun:=fun p=>⟨p.2,e p.1⟩,invFun:=fun q=>(e.symm q.2,q.1),left_inv:=fun _=>by simp,right_inv:=fun _=>by simp}
    refine ⟨{V:=Bool,chart:=fun _=>C,ends:=names,whereAt:=fun x=>(match_ x.1).1,weight:=fun x=>(match_ x.1).2}⟩
  | cross r b f=>
    obtain ⟨C,e,match_⟩:=nonorientable r b f
    let book:Crosscap.Faces b×Bool≃C.J:=(Equiv.prodCongr (Equiv.refl _) side).trans e
    let names:(Crosscap.Faces b×Bool)≃(v:Unit)×C.J:=
      {toFun:=fun p=>⟨(),book p⟩,invFun:=fun q=>book.symm q.2,left_inv:=fun _=>book.symm_apply_apply _,right_inv:=by rintro ⟨⟨⟩,y⟩; simp}
    refine ⟨{V:=Unit,chart:=fun _=>C,ends:=names,whereAt:=fun x=>(match_ (x.1,side x.2)).1,weight:=fun x=>(match_ (x.1,side x.2)).2}⟩
#print axioms Source.two_sheets
end WellNestedWordProblem.RelativeSurfaceMaps
