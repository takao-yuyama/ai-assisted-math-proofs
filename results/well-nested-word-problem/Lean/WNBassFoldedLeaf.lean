import WNBassExtremalVertex
import WNBassNonabelianVertex
import WNBassVertexBasis
import WNGraphPairFoldedMaximum
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers
open WellNestedMCFG MullerSchupp.GrammarDifferences MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G V X T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (d:Domain a) (o:Orbit a) [DecidableEq X] (u:Fix a (d.point o)≃*FreeGroup X)

structure FoldedLeaf where
  generator:∀q,Rim (a:=a) (representative d q)
  spans:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,generator q^n=w
  words:Multiword (Ports d o) X
  represents:Represents (multiword d o generator u) words
  maximum:FoldedMaximum words
  nonempty:∀i,0<(words i).length
  marking:Marked d o generator words

theorem folded_vertex [Fintype X] [Nontrivial X] (m:MullerSchupp.CenterGeometry.Marking ev) (end_:OneEnded ev)
    (no:NoInversion a) (fin:FiniteEdgeOrbits a)
    (cyclic:∀x y,t.Adj x y → (letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G)))) :
    Nonempty (FoldedLeaf d o u) := by
  let _ : Finite (EdgeClass a):=finite_edge_classes fin
  let _ : Fintype (Ports d o):=Fintype.ofFinite _
  obtain ⟨z,span⟩:=rim_generators d (geometric_edges cyclic)
  obtain ⟨v,rep,⟨M⟩⟩:=folded_maximum _ (nonsplit d o z u no span m end_)
  obtain ⟨mark⟩:=marked d o z u rep
  exact ⟨⟨z,span,v,rep,M,rows_positive d o z u rep (geometric_live cyclic) span,mark⟩⟩

theorem folded_leaf (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (end_:OneEnded ev) (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (no:NoInversion a) (fin:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (cyclic:∀x y,t.Adj x y → (letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (free:∀v,IsFreeGroup (Fix a v)) :
    let D:=connectedDomain a
    ∃(q:Orbit a) (B:Type) (_:Fintype B) (_:DecidableEq B) (_:Nontrivial B) (basis:Fix a (D.point q)≃*FreeGroup B),
      Nonempty (FoldedLeaf D q basis) := by
  classical
  let D:=connectedDomain a
  obtain ⟨q,non⟩:=nonabelian_vertex D m wp nf (live_of_nontorsion tf (geometric_live cyclic)) bad
  let H:=Fix a (D.point q)
  let _ : IsFreeGroup H:=free _
  let B:=IsFreeGroup.Generators H
  let basis:H≃*FreeGroup B:=IsFreeGroup.toFreeGroup H
  let _ : Nontrivial B:=many_basis basis non
  let _ : Finite B:=finite_basis D q basis no fin (geometric_edges cyclic) m end_
  let _ : Fintype B:=Fintype.ofFinite B
  exact ⟨q,B,inferInstance,inferInstance,inferInstance,basis,folded_vertex D q basis m end_ no fin cyclic⟩

variable {d o u} [Fintype X] [Fintype (Ports d o)] (W:FoldedLeaf d o u)
open WellNestedWordProblem.GraphPair.Whitehead.Maximum
theorem FoldedLeaf.middle_stars (no:NoInversion a) (p:BasePieces W.maximum.toRealization)
    (i j:InPiece W.maximum.toRealization W.nonempty p) (k:FreeGroup (BaseBasis W.maximum.toRealization p))
    (hit:a.act (baseMap W.maximum.toRealization p W.marking.embed k)
        (liftedSite W.maximum.toRealization W.nonempty p W.marking.embed a W.marking.site i)=
      liftedSite W.maximum.toRealization W.nonempty p W.marking.embed a W.marking.site j) :
    i=j ∧ k∈Subgroup.zpowers (basedRim W.maximum.toRealization W.nonempty j) :=
  middle_essential W.maximum.toRealization W.nonempty p W.marking.embed a W.marking.site (W.marking.detect no W.spans) i j k hit

#print axioms folded_leaf
#print axioms FoldedLeaf.middle_stars
end WellNestedWordProblem.BassSerre.CyclicVertex
