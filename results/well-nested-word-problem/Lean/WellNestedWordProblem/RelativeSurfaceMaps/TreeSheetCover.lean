import WellNestedWordProblem.RelativeSurfaceMaps.SelectedEdges
import WNBassCyclicProjection

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre Function
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

noncomputable abbrev sourceOrbit (q:EdgeClass a):=orbitOf a (representative d q).src
noncomputable abbrev targetOrbit (q:EdgeClass a):=orbitOf a (representative d q).dst

/-- Realize any finite partial edge matching directly as a finite
permutation cover of the acting group, including actions with
nontrivial edge stabilizers. Coordinates at the two ends of each
specified lift agree on that physical sheet. -/
theorem tree_sheet_cover [Finite (Orbit a)] (no:NoInversion a) (C:Orbit a→Type) [∀v,Finite (C v)]
    (S:EdgeClass a→Type) (left:∀q,S q→C (sourceOrbit d q)) (right:∀q,S q→C (targetOrbit d q))
    (li:∀q,Injective (left q)) (ri:∀q,Injective (right q)):
    ∃(Ω:Type) (_:Finite Ω) (π:G→*Equiv.Perm Ω) (frame:V→Equiv.Perm Ω) (mark:∀v,C v→Ω),
      (∀v,Injective (mark v)) ∧ (∀(g:G) (v:V),π g*frame v=frame (a.act g v)) ∧
      (∀(v:V) (g:G),a.act g v=v→π g=1) ∧ ∀q (i:S q),
        frame (representative d q).src (mark _ (left q i))=frame (representative d q).dst (mark _ (right q i)):=by
  classical
  let Ω:=Σv,C v
  let mark (v:Orbit a) (b:C v):Ω:=⟨v,b⟩
  have mi (v:Orbit a):Injective (mark v):=fun _ _ eq=>eq_of_heq (Sigma.mk.inj eq).2
  let _ (q:EdgeClass a):Finite (S q):=Finite.of_injective _ (li q)
  choose σ agrees using fun q=>Equiv.Perm.exists_extending_pair
    (fun i:S q=>mark _ (right q i)) (fun i:S q=>mark _ (left q i)) ((mi _).comp (ri q)) ((mi _).comp (li q))
  let f:LabelFamily (Z:=Equiv.Perm Ω) d:=fun _=>1
  have quiet (g:G) (v:V):twist d f g v=1:=by
    simp [BassSerre.twist,localValue,valueAt,f]
  have ok:Agreement f σ:=by intro q g _;simp [forwardValue,quiet]
  let L:=agreedLabels f σ no ok
  let frame:=pot L
  let π:=develop L
  have step (g:G) (v:V):π g*frame v=frame (a.act g v):=by
    rw [show π g=frame (a.act g v)*twist d f g v*(frame v)⁻¹ from computes L g v,quiet]
    group
  have rep (q:EdgeClass a):L.edge (representative d q)=σ q:=by
    change readEdge f σ _=_
    have unit:a.onEdge (1:G) (representative d q)=representative d q:=edge_one a _
    simpa [points,unit,forwardValue,quiet] using moved_value f σ no ok q 1 true
  refine ⟨Ω,inferInstance,π,frame,mark,mi,step,?_,?_⟩
  · intro v g fixes
    apply mul_right_cancel (b:=frame v)
    rw [step,fixes,one_mul]
  · intro q i
    have edgeEq:frame (representative d q).dst=frame (representative d q).src*σ q:=(pot_edge L _).trans (congrArg _ (rep q))
    rw [edgeEq,Equiv.Perm.mul_apply,agrees]

#print axioms tree_sheet_cover
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
