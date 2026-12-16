import WNGraphPairAdmissibleMaximum
import WNGraphPairVertexObstruction
namespace WellNestedWordProblem.GraphPair.RelativeVertex
open WellNestedWordProblem.SurfaceGraph.Presentation WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.ResidualFreeFactors
variable {V E X:Type} {A:V→Type} [∀v,Group (A v)] (D:Graph A E) (o:V)
abbrev Incidences := {e:E // D.src e=o} ⊕ {e:E // D.dst e=o}
def attaching : Incidences D o→A o
  | .inl ⟨z,h⟩=>h ▸ D.first z
  | .inr ⟨z,h⟩=>h ▸ D.second z
variable [DecidableEq X] (u:A o≃*FreeGroup X)
noncomputable def words : Multiword (Incidences D o) X:=fun i=>(u (attaching D o i)).toWord
theorem reads (i:Incidences D o) : eval (words D o u i)=u (attaching D o i) := by
  rw [←mk_eval,words,FreeGroup.mk_toWord]

theorem equivalence : HasFreeSplitting (words D o u) ↔
    ∃(L R:Type) (_:Group L) (_:Group R) (_:Nontrivial L) (_:Nontrivial R),∃e:A o≃*Monoid.Coprod L R,
      (∀z (h:D.src z=o),Elliptic o e (h ▸ D.first z)) ∧ (∀z (h:D.dst z=o),Elliptic o e (h ▸ D.second z)) := by
  constructor
  · rintro ⟨L,R,gl,gr,nl,nr,e,rel⟩
    refine ⟨L,R,gl,gr,nl,nr,u.trans e,?_,?_⟩
    · intro z h; simpa only [reads,attaching,Elliptic,MulEquiv.trans_apply] using rel (.inl ⟨z,h⟩)
    · intro z h; simpa only [reads,attaching,Elliptic,MulEquiv.trans_apply] using rel (.inr ⟨z,h⟩)
  · rintro ⟨L,R,gl,gr,nl,nr,e,first,second⟩
    refine ⟨L,R,gl,gr,nl,nr,u.symm.trans e,?_⟩
    rintro (⟨z,h⟩|⟨z,h⟩) <;> simp only [reads,attaching,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
    · exact first z h
    · exact second z h

theorem vertex_irreducible (faith:Function.Injective (inclusion D o)) (ind:Indecomposable (PiOne D)) : ¬HasFreeSplitting (words D o u) := by
  intro split
  obtain ⟨L,R,gl,gr,nl,nr,e,first,second⟩:=(equivalence D o u).mp split
  exact no_relative D o e faith ind first second

theorem vertex_maximum [Finite E] [Fintype X] [Nontrivial X] (faith:Function.Injective (inclusion D o))
    (ind:Indecomposable (PiOne D)) : ∃v:Multiword (Incidences D o) X,Represents (words D o u) v ∧ Nonempty (Maximum v) := by
  let _ : Fintype (Incidences D o):=Fintype.ofFinite _
  exact admissible_maximum _ (vertex_irreducible D o u faith ind)

#print axioms vertex_maximum
end WellNestedWordProblem.GraphPair.RelativeVertex
