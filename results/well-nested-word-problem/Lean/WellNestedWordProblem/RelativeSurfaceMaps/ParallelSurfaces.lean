import WellNestedWordProblem.RelativeSurfaceMaps.ParallelMaps
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {I J H K:Type} [Fintype I] [Fintype J] [Group H] [Group K] {rim:I→K} {target:J→H}
def Surface.eulerDefect (S:Surface target):ℤ:=by
  cases S with
  | orient g b K m f=>exact 2*(g:ℤ)+b-1
  | cross r b f=>exact (r:ℤ)+b
private def endsOfAnnulus:Bool≃Fin 2 where
  toFun b:=if b then 0 else 1
  invFun:=Annulus.plus
  left_inv b:=by cases b <;> rfl
  right_inv i:=by fin_cases i <;> rfl
variable (P:Parallel rim target)
variable (make:Hom target rim→Surface target) (cod:∀f,I≃(make f).J)
variable (labels:∀f i,(make f).port (cod f i)=f.port i) (weights:∀f i,(make f).degree (cod f i)=f.degree i)
noncomputable def Parallel.pieces : Parts P.project P.onto→Surface target
  | .inl b=>make (P.copy b)
  | .inr v=>.orient 0 1 Annulus.K Annulus.model (P.annulus v)
noncomputable def Parallel.names : (v:Parts P.project P.onto)→Rims P.project P.onto v≃(P.pieces make v).J
  | .inl b=>cod (P.copy b)
  | .inr _=>endsOfAnnulus
include labels in
theorem Parallel.names_port (v:Parts P.project P.onto) (z:Rims P.project P.onto v):
    (P.pieces make v).port (P.names make cod v z)=name P.project P.onto v z:=by
  cases v with
  | inl b=>exact labels _ _
  | inr v=>cases z <;> rfl
include weights in
theorem Parallel.names_deg (v:Parts P.project P.onto) (z:Rims P.project P.onto v):
    (P.pieces make v).degree (P.names make cod v z)=1:=by
  cases v with
  | inl b=>exact weights _ _
  | inr v=>rfl
include P labels weights in
theorem Parallel.resolve (x:ℤ) (neg:∀f,(make f).eulerDefect=x):
    ∃answer:Admissible target,answer.sheets=2 ∧ (∑v, (answer.piece v).eulerDefect)=2*x:=by
  classical
  let V:=Parts P.project P.onto
  let Z (v:V):=P.pieces make v
  let raw:(q:At P.project P.onto)→J:=fun q=>name P.project P.onto q.1 q.2
  let label (q:(v:V)×(Z v).J):=(Z q.1).port q.2
  let weight (q:(v:V)×(Z v).J):=(Z q.1).degree q.2
  let e:At P.project P.onto≃(v:V)×(Z v).J:=Equiv.sigmaCongrRight (P.names make cod)
  have equal (i:J):total label weight i=2:=by
    let eq:=restrictEquiv e raw label (fun q=>P.names_port make cod labels q.1 q.2) i
    rw [←touches P.project P.onto i,sum_over,sum_over]
    exact (Fintype.sum_equiv eq _ _ (fun b=>(P.names_deg make cod weights b.val.1 b.val.2).symm)).symm
  let answer:Admissible target:={V:=V,piece:=Z,sheets:=2,pos:=by decide,uniform:=equal}
  refine ⟨answer,rfl,?_⟩
  change (∑v:Bool⊕Rest P.project P.onto,(Z v).eulerDefect)=_
  let _ : Fintype (Rest P.project P.onto):=Fintype.ofFinite _
  have split:(@Finset.univ _ (partsFinite P.project P.onto))=Finset.univ.disjSum Finset.univ:=by
    ext v; cases v <;> simp
  rw [split,Finset.sum_disjSum]
  have left (b:Bool):(Z (.inl b)).eulerDefect=x:=neg _
  have right (v:Rest P.project P.onto):(Z (.inr v)).eulerDefect=0:=by rfl
  simp [left,right,two_mul]

theorem Parallel.orientable_resolution {g b:ℕ} (m:Model K g (b+1)) (P:Parallel m.generators.boundary target):
    ∃answer:Admissible target,answer.sheets=2 ∧ (∑v,(answer.piece v).eulerDefect)=2*(2*(g:ℤ)+b-1):=
  P.resolve (fun f=>.orient g b K m f) (fun _=>Equiv.refl _) (fun _ _=>rfl) (fun _ _=>rfl) _ (fun _=>rfl)
theorem Parallel.nonorientable_resolution (r b:ℕ) (P:Parallel (fun j:Crosscap.Faces b=>value FreeGroup.of (Crosscap.rims (r+1) b j)) target):
    ∃answer:Admissible target,answer.sheets=2 ∧ (∑v,(answer.piece v).eulerDefect)=2*((r:ℤ)+b):=
  P.resolve (fun f=>.cross r b f) (fun _=>Equiv.refl _) (fun _ _=>rfl) (fun _ _=>rfl) _ (fun _=>rfl)
#print axioms Parallel.orientable_resolution
#print axioms Parallel.nonorientable_resolution
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
