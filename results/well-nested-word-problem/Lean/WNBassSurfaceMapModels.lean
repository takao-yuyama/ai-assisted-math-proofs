import WNBassSurfacePeripheralCosets
import WNSurfaceGraphOrientationStars
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G K J:Type} [Group G] [Group K] (A:BassSerre.CyclicVertex.CylinderAtlas G) (l:A.Old)
/-- The intrinsic map of group pairs, before choosing a polygon for its source. -/
structure PeripheralData (rim:J→K) where
  hom:K→*Fix A.a (A.d.point l.val)
  faithful:Function.Injective hom
  port:J→BassSerre.CyclicVertex.Ports A.d l.val
  degree:J→ℕ
  positive:∀j,0<degree j
  sign:J→Bool
  turn:J→Fix A.a (A.d.point l.val)
  reads:∀j,hom (rim j)=turn j*(signed (sign j) (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j)))^(degree j)*(turn j)⁻¹
  essential:∀i j x,port i=port j→(turn j)⁻¹*hom x*turn i∈Subgroup.zpowers (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (port j))→
    i=j ∧ x∈Subgroup.zpowers (rim j)
variable {A l} {rim:J→K} (P:PeripheralData A l rim)
theorem PeripheralData.stars (i j:J) (x:K)
    (eq:A.a.act (P.hom x:G) (surfaceSite P.port P.turn i)=surfaceSite P.port P.turn j):
    i=j ∧ x∈Subgroup.zpowers (rim j):=by
  obtain ⟨h,m⟩:=(same_coset P.hom P.port P.turn i j x).mp eq
  exact P.essential i j x h m
variable {X:Type} [Fintype X] [Fintype J]
def orientable (w:J→Word X) (complete:Function.Bijective (letterAt w)) (P:PeripheralData A l (fun j=>value FreeGroup.of (w j))):
    Chart A l:=⟨X,J,w,complete,P.hom,P.faithful,P.port,P.degree,P.positive,P.sign,P.turn,P.reads,P.essential⟩

private theorem signed_power {H:Type} [Group H] (b d:Bool) (t u:H) (n:ℕ):
    signed b (t*(signed d u)^n*t⁻¹)=t*(signed (b==d) u)^n*t⁻¹:=by
  cases b <;> cases d <;> simp [signed,mul_assoc,inv_pow]
theorem nonorientable (r b:ℕ)
    (P:PeripheralData A l (fun j:Crosscap.Faces b=>value FreeGroup.of (Crosscap.rims (r+1) b j))):
    ∃(chart:Chart A l) (faces:Crosscap.Ends b≃chart.J),
      ∀j,chart.port (faces j)=P.port j.1 ∧ chart.degree (faces j)=P.degree j.1:=by
  classical
  let f:FreeGroup (Crosscap.Name (r+1) b)→*G:=(Fix A.a (A.d.point l.val)).subtype.comp P.hom
  obtain ⟨Y,fin,β,W,s,once,words,stars⟩:=Crosscap.oriented_stars r b f A.a (surfaceSite P.port P.turn) P.stars
  let _ := Fintype.ofFinite Y
  let ψ:=P.hom.comp ((Crosscap.K r b).subtype.comp β.toMonoidHom)
  let c (j:Crosscap.Ends b):=P.hom (s j)*P.turn j.1
  let sg (j:Crosscap.Ends b):=(j.2==.front)==P.sign j.1
  have reads (j):ψ (value FreeGroup.of (W j))=c j*(signed (sg j) (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (P.port j.1)))^(P.degree j.1)*(c j)⁻¹:=by
    change P.hom (β (value FreeGroup.of (W j))).val=_
    rw [words,map_mul,map_mul,map_inv,←signed_map,P.reads,signed_power]
    change _=(P.hom (s j)*P.turn j.1)*_*(P.hom (s j)*P.turn j.1)⁻¹
    dsimp [sg]; group
  let π:Crosscap.Ends b→BassSerre.CyclicVertex.Ports A.d l.val:=fun j=>P.port j.1
  have loc (j:Crosscap.Ends b):surfaceSite π c j=A.a.act (f (s j)) (surfaceSite P.port P.turn j.1):=by
    change A.a.act (f (s j)*(P.turn j.1:G)) _=_; rw [BassSerre.act_mul]; rfl
  have ess (i j:Crosscap.Ends b) (x:FreeGroup Y) (pi:π i=π j)
      (mem:(c j)⁻¹*ψ x*c i∈Subgroup.zpowers (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (π j))):
      i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (W j)):=by
    have eq:=(same_coset ψ π c i j x).mpr ⟨pi,mem⟩
    rw [loc,loc] at eq
    exact stars i j x eq
  let R:Chart A l:=⟨Y,Crosscap.Ends b,W,once,ψ,P.faithful.comp (Subtype.val_injective.comp β.injective),
    π,fun j=>P.degree j.1,fun j=>P.positive j.1,sg,c,reads,ess⟩
  exact ⟨R,Equiv.refl _,fun _=>⟨rfl,rfl⟩⟩
#print axioms nonorientable
end WellNestedWordProblem.RelativeSurfaceMaps
