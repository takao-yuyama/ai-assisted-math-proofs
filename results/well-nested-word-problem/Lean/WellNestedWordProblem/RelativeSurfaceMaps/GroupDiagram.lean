import WellNestedWordProblem.RelativeSurfaceMaps.BassUniversal
import WNBassCyclicAttachments
import WellNestedWordProblem.RelativeSurfaceMaps.SewingRank

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Sewing WellNestedWordProblem.SurfaceGraph.Spanning
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

theorem spelled_value {A Z:Type} [Group Z] [DecidableEq A] (f:A→Z) (x:FreeGroup A):
    value f x.toWord=FreeGroup.lift f x:=by
  have words (w:Word A):value f w=FreeGroup.lift f (FreeGroup.mk w):=by
    rw [FreeGroup.lift_mk]
    unfold value
    congr 1
    apply List.map_congr_left
    rintro ⟨i,b⟩ _
    cases b <;> rfl
  simpa only [FreeGroup.mk_toWord] using words x.toWord

variable {X:Orbit a→Type} [∀v,DecidableEq (X v)]
variable (b:∀v,FreeFactors.Fix a (d.point v)≃*FreeGroup (X v))
variable (z:∀q,Rim (a:=a) (representative d q))
variable (tree:Choice (fun q=>orbitOf a (representative d q).src) (fun q=>orbitOf a (representative d q).dst))

noncomputable abbrev orbitDatum:Datum X (EdgeClass a) where
  src q:=orbitOf a (representative d q).src
  dst q:=orbitOf a (representative d q).dst
  front q:=(b _ (leftRim d _ (z q))).toWord
  back q:=((b _ (rightRim d _ (z q)))⁻¹).toWord
  tree:=tree

def embedBasis (v:Orbit a):FreeGroup (X v)→*G:=(FreeFactors.Fix a (d.point v)).subtype.comp (b v).symm.toMonoidHom

theorem read_basis (v:Orbit a) (x:FreeGroup (X v)):
    value (fun j=>embedBasis d b v (FreeGroup.of j)) x.toWord=embedBasis d b v x:=by
  rw [spelled_value];exact (FreeGroup.lift_unique _ (fun _=>rfl)).symm

variable (internal:∀q,inTree tree q ↔ Internal d q)
noncomputable def ambientValues:Based (orbitDatum d b z tree) G where
  vertex v j:=embedBasis d b v (FreeGroup.of j)
  seam:=generator d
  gluing q:=by
    dsimp only [orbitDatum]
    rw [read_basis d b,read_basis d b,map_inv,inv_inv]
    simpa [embedBasis,generator,stepValue] using port_conjugate d (representative d q) (z q)
  trivial q h:=generator_internal (d:=d) ((internal q).mp h)

variable (no:NoInversion a) (span:∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v)

/-- The group of the given action itself realizes the standard based
presentation by vertex generators and cyclic edge relations. -/
noncomputable def ambientRepresents:Represents (orbitDatum d b z tree) (inTree tree) G where
  gen:=ambientValues d b z tree internal
  lift {L} _ w:=by
    let f:LabelFamily (Z:=L) d:=fun v=>(FreeGroup.lift (w.vertex v)).comp (b v).toMonoidHom
    have ok:Agreement f w.seam:=by
      apply cyclic_agreement f w.seam z span
      intro q
      have rel:=w.gluing q
      dsimp only [orbitDatum] at rel
      rw [spelled_value,spelled_value,map_inv,inv_inv] at rel
      exact rel
    have quiet (q) (h:Internal d q):w.seam q=1:=w.trivial q ((internal q).mpr h)
    obtain ⟨φ,acts,unique⟩:=realizes_agreement d f w.seam no ok quiet
    have onBasis (v:Orbit a) (i:X v): φ (embedBasis d b v (FreeGroup.of i))=w.vertex v i:=by
      have hit:=acts.1 v ((b v).symm (FreeGroup.of i))
      simpa [embedBasis,f] using hit
    refine ⟨φ,Values.ext onBasis acts.2,fun ψ eq=>unique ψ ⟨?_,?_⟩⟩
    · intro v h
      have local_:ψ.comp (embedBasis d b v)=FreeGroup.lift (w.vertex v):=by
        apply FreeGroup.ext_hom
        intro i
        rw [FreeGroup.lift_apply_of]
        exact congrArg (fun γ:Based (orbitDatum d b z tree) L=>γ.vertex v i) eq
      simpa [embedBasis,f] using DFunLike.congr_fun local_ (b v h)
    · intro q
      exact congrArg (fun γ:Based (orbitDatum d b z tree) L=>γ.seam q) eq

#print axioms ambientRepresents
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
