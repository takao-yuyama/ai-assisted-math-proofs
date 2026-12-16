import WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
import WNSurfaceGraphPresentation
import Mathlib.Logic.Equiv.Fintype

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open Function WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Presentation
variable {V E:Type} [Finite V] {A:V→Type} [∀v,Group (A v)] (D:Graph A E)
variable (C:V→Type) [∀v,Finite (C v)] (S:E→Type)
variable (left:∀e,S e→C (D.src e)) (right:∀e,S e→C (D.dst e))

/-- An edge-sheet matching with injective ends embeds, vertex by
vertex and edge by edge, in one finite permutation representation of
the actual graph-of-groups fundamental group. Vertex groups act
trivially on the sheets, and edge letters transport the prescribed
ends after the spanning-tree change of coordinates. -/
theorem cover_of_partial_stars (li:∀e,Injective (left e)) (ri:∀e,Injective (right e)):
    ∃(Ω:Type) (_:Finite Ω) (π:PiOne D→*Equiv.Perm Ω) (point:∀v,C v→Ω),
      (∀v,Injective (point v)) ∧ (∀v (a:A v),π (inclusion D v a)=1) ∧
      ∀e (i:S e),π (edgeGen D e) (point (D.dst e) (right e i))=point (D.src e) (left e i):=by
  classical
  let Ω:=Σv,C v
  let inc (v:V) (c:C v):Ω:=⟨v,c⟩
  have inject (v:V):Injective (inc v):=fun _ _ h=>eq_of_heq (Sigma.mk.inj h).2
  let (e:E):Finite (S e):=Finite.of_injective _ (li e)
  choose perm endpoint using fun e=>Equiv.Perm.exists_extending_pair
    (fun i:S e=>inc (D.dst e) (right e i)) (fun i:S e=>inc (D.src e) (left e i))
    ((inject _).comp (ri e)) ((inject _).comp (li e))
  let act:LocalAction (H:=Equiv.Perm Ω) D:=⟨fun _=>1,perm,by intro e;simp⟩
  let π:=representation D act
  let mark (v:V) (c:C v):Ω:=(gauge D.tree perm v) (inc v c)
  refine ⟨Ω,inferInstance,π,mark,fun v=>(gauge D.tree perm v).injective.comp (inject v),?_,?_⟩
  · intro v a
    change representation D act (inclusion D v a)=1
    rw [vertex_value]
    simp [vert,act]
  · intro e i
    have gen:π (edgeGen D e)=move D act e:=PresentedGroup.toGroup.of ..
    rw [gen]
    change (gauge D.tree perm (D.src e)*perm e*(gauge D.tree perm (D.dst e))⁻¹)
      ((gauge D.tree perm (D.dst e)) (inc (D.dst e) (right e i)))=_
    simpa [Equiv.Perm.mul_apply,mark] using congrArg (fun p:Ω=>(gauge D.tree perm (D.src e)) p) (endpoint e i)

#print axioms cover_of_partial_stars
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
