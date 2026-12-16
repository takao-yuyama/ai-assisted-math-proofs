import WellNestedWordProblem.RelativeSurfaceMaps.Annulus
import WellNestedWordProblem.RelativeSurfaceMaps.BoundaryMultiplicity
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {I J H K:Type} [Fintype I] [Fintype J] [Group H] [Group K]
variable (rim:I→K) (target:J→H)
/-- After the cyclic attaching maps have become degree one, the marked
peripherals on each surface rim are conjugates of this common generator. -/
structure Parallel where
  project:J→I
  onto:Function.Surjective project
  hom:K→*H
  injective:Function.Injective hom
  direction:J→Bool
  turn:J→H
  reads:∀j,hom (rim (project j))=turn j*signed (direction j) (target j)*(turn j)⁻¹
  live:∀i,Function.Injective (fun n:ℤ=>hom (rim i)^n)
variable {rim target} (P:Parallel rim target)
include P in
private theorem preimage (j:J) (x:K) (h:(P.turn j)⁻¹*P.hom x*P.turn j∈Subgroup.zpowers (target j)):
    x∈Subgroup.zpowers (rim (P.project j)):=by
  obtain ⟨n,hn⟩:=h
  change target j^n=_ at hn
  let v:=if P.direction j then n else -n
  have inv:(signed (P.direction j) (target j))^v=(target j)^n:=by
    cases e:P.direction j <;> simp [e,v,signed]
  refine ⟨v,P.injective ?_⟩
  rw [map_zpow,P.reads]
  change ((MulAut.conj (P.turn j)) (signed (P.direction j) (target j)))^v=_
  rw [←map_zpow,inv,hn,MulAut.conj_apply]; group
noncomputable def Parallel.copy (b:Bool):Hom target rim where
  hom:=P.hom
  faithful:=P.injective
  port:=name P.project P.onto (.inl b)
  degree _:=1
  positive _:=by decide
  sign i:=P.direction (name P.project P.onto (.inl b) i)
  turn i:=P.turn (name P.project P.onto (.inl b) i)
  reads i:=by rw [pow_one]; exact (congrArg (fun i=>P.hom (rim i)) (along P.project P.onto b i).symm).trans (P.reads _)
  essential i j x eq hit:=by
    have loc:i=j:=(along P.project P.onto b i).symm.trans ((congrArg P.project eq).trans (along P.project P.onto b j))
    subst i
    refine ⟨rfl,?_⟩
    simpa only [along] using preimage P _ x hit
noncomputable def Parallel.token (j:Rest P.project P.onto) (i:Fin 2):=name P.project P.onto (.inr j) (Annulus.plus i)
theorem Parallel.projection (j:Rest P.project P.onto) (i:Fin 2):P.project (P.token j i)=j.1:=by
  unfold Parallel.token
  cases Annulus.plus i
  · exact (Rotation.turn P.project j.1 j.2.val).property
  · exact j.2.val.property
private theorem signed_conj (b d:Bool) (t u:H):
    signed b (t*signed d u*t⁻¹)=t*signed (b==d) u*t⁻¹:=by cases b <;> cases d <;> simp [signed,mul_assoc]
noncomputable def Parallel.annulus (j:Rest P.project P.onto):Hom target Annulus.model.generators.boundary where
  hom:=Annulus.attach (P.hom (rim j.1))
  faithful:=Annulus.attach_injective _ (P.live j.1)
  port:=P.token j
  degree _:=1
  positive _:=by decide
  turn i:=P.turn (P.token j i)
  sign i:=Annulus.plus i==P.direction (P.token j i)
  reads i:=by
    rw [pow_one,Annulus.direction,←signed_map]
    rw [show Annulus.attach (P.hom (rim j.1)) (FreeGroup.of Annulus.a)=P.hom (rim j.1) from FreeGroup.lift_apply_of]
    have eq:P.hom (rim j.1)=P.turn (P.token j i)*signed (P.direction (P.token j i)) (target (P.token j i))*(P.turn (P.token j i))⁻¹:=
      (congrArg (fun k=>P.hom (rim k)) (P.projection j i).symm).trans (P.reads _)
    rw [eq,signed_conj]
  essential i k x same _:=by
    refine ⟨?_,Annulus.spans k x⟩
    fin_cases i <;> fin_cases k
    · rfl
    · exact (annulus_distinct P.project P.onto j same).elim
    · exact (annulus_distinct P.project P.onto j same.symm).elim
    · rfl
#print axioms Parallel.annulus
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
