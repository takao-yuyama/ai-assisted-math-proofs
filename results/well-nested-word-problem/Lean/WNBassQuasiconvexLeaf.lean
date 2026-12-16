import WNBassFoldedLeaf
import WNBassQuasiconvexVertices
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers
open WellNestedMCFG MullerSchupp.GrammarDifferences MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G H V T U:Type} [Group G] [Group H] {t:Rooted V} {a:Action G V t} {ev:T→G} {marks:U→H}

/-- A one-ended leaf may be given by the quasiconvex stabilizers in
an ambient marked group. Finite generation of its vertex groups and
the finite noncyclic basis are both derived. -/
theorem quasiconvex_leaf (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (end_:OneEnded ev) (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (no:NoInversion a) (fin:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (cyclic:∀x y,t.Adj x y → (letI:=Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (vf:∀v,IsVirtuallyFree (Fix a v)) (ambient:MullerSchupp.CenterGeometry.Marking marks) (ι:G→*H) (inj:Function.Injective ι)
    (conv:∀v,∃P,SetConvex (wordDistance ambient) (ι '' (Fix a v:Set G)) P) :
    let D:=connectedDomain a
    ∃(q:Orbit a) (B:Type) (_:Fintype B) (_:DecidableEq B) (_:Nontrivial B) (basis:Fix a (D.point q)≃*FreeGroup B),
      Nonempty (FoldedLeaf D q basis) :=
  folded_leaf m wp end_ tf bad no fin nf cyclic (free_from_quasiconvex ambient ι inj tf vf conv)

#print axioms quasiconvex_leaf
end WellNestedWordProblem.BassSerre.CyclicVertex
