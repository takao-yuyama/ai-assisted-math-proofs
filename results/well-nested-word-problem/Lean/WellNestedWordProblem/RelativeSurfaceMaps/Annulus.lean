import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceOrientation
namespace Annulus
abbrev A:=WellNestedWordProblem.SurfaceGraph.Name 0 1
abbrev K:=FreeGroup A
def a:A:=.inr 0
theorem only (x:A):x=a:=by rcases x with (h|h)|i; exact h.elim0; exact h.elim0; exact congrArg Sum.inr (Subsingleton.elim _ _)
noncomputable abbrev model:=freeModel 0 1
theorem at_zero:model.generators.boundary 0=FreeGroup.of a:=by
  change (freeBasis 0 1).boundary (0:Fin 2)=_
  rw [show (0:Fin 2)=(0:Fin 1).castSucc from rfl]
  simp [freeBasis,leaveOne,rimGen,a]
theorem at_one:model.generators.boundary 1=(FreeGroup.of a)⁻¹:=by
  change (freeBasis 0 1).boundary (1:Fin 2)=_
  rw [show (1:Fin 2)=Fin.last 1 from rfl]
  simp [freeBasis,leaveOne,letters,clashes,edges,rimGen,a]
  exact Fin.snoc_last ..
theorem all (x:K):∃n:ℤ,(FreeGroup.of a)^n=x:=by
  induction x using FreeGroup.induction_on with
  | one=>exact ⟨0,zpow_zero _⟩
  | of i=>exact ⟨1,by rw [only i,zpow_one]⟩
  | inv_of i _=>exact ⟨-1,by rw [only i,zpow_neg_one]⟩
  | mul i j ih jh=>obtain ⟨r,hr⟩:=ih; obtain ⟨s,hs⟩:=jh; exact ⟨r+s,by rw [zpow_add,hr,hs]⟩
def plus (i:Fin 2):Bool:=decide (i=0)
theorem direction (i:Fin 2):model.generators.boundary i=signed (plus i) (FreeGroup.of a):=by fin_cases i; exact at_zero; exact at_one
theorem spans (i:Fin 2) (x:K):x∈Subgroup.zpowers (model.generators.boundary i):=by
  obtain ⟨n,hn⟩:=all x; rw [direction]
  cases h:plus i
  · exact ⟨-n,by change (FreeGroup.of a)⁻¹^(-n)=_; rw [zpow_neg,inv_zpow,inv_inv]; exact hn⟩
  · exact ⟨n,hn⟩
variable {H:Type} [Group H] (u:H)
noncomputable def attach:K→*H:=FreeGroup.lift (fun _=>u)
theorem attach_injective (inf:Function.Injective (fun n:ℤ=>u^n)):Function.Injective (attach u):=by
  intro x y eq
  obtain ⟨i,rfl⟩:=all x; obtain ⟨j,rfl⟩:=all y
  have g:attach u (FreeGroup.of a)=u:=FreeGroup.lift_apply_of
  rw [map_zpow,map_zpow,g] at eq
  exact congrArg (fun n:ℤ=>(FreeGroup.of a)^n) (inf eq)
#print axioms attach_injective
end Annulus
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
