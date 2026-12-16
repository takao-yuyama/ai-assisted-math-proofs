import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
import WNBassAtlasIrreducible
import WNBassEssentialSurfaceSubgroup
import WNBassQuasiconvexCylinderAtlas
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.GraphPair.Whitehead
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences MullerSchupp.VirtuallyFreeWords WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G} {A:BassSerre.CyclicVertex.CylinderAtlas G}
namespace Relative
variable (existence:Existence)
include existence in
theorem per_vertex (mark:MullerSchupp.CenterGeometry.Marking ev) (end_:OneEnded ev) (l:A.Old) (non:¬IsMulCommutative (Fix A.a (A.d.point l.val))):
    Nonempty (Admissible (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z)):=by
  let _:=BassSerre.CyclicVertex.many_basis (A.chosen l).basis non
  exact existence _ _ _ (A.chosen l).basis (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z) (A.port_nonunit l) (A.pair_irreducible mark end_ l)

variable {l:A.Old} (P:Admissible (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z))
abbrev Logical:= (v:P.V)×(P.piece v).J
abbrev Local:= (v:P.V)×(P.piece v).localized.J
def localize:Logical P≃Local P:=Equiv.sigmaCongrRight (fun v=>(P.piece v).names)
theorem local_mass (i:BassSerre.CyclicVertex.Ports A.d l.val):
    total (fun q:Local P=>(P.piece q.1).localized.port q.2) (fun q=>(P.piece q.1).localized.degree q.2) i=P.sheets:=by
  classical
  let t (v:Logical P):=(P.piece v.1).port v.2
  let u (v:Local P):=(P.piece v.1).localized.port v.2
  let wt (v:Logical P):=(P.piece v.1).degree v.2
  let wu (v:Local P):=(P.piece v.1).localized.degree v.2
  let e:=localize P
  let q:=restrictEquiv e t u (fun v=>(P.piece v.1).port_local v.2) i
  change total u wu i=P.sheets
  rw [←P.uniform i,sum_over,sum_over]
  exact (Fintype.sum_equiv q _ _ (fun b=>((P.piece b.val.1).degree_local b.val.2).symm)).symm

include existence in
theorem sources (mark:MullerSchupp.CenterGeometry.Marking ev) (end_:OneEnded ev) (non:∀l:A.Old,¬IsMulCommutative (Fix A.a (A.d.point l.val))):
    Nonempty (Sources A):=by
  classical
  let local_ (l:A.Old):=(per_vertex existence mark end_ l (non l)).some
  exact ⟨{
    V:=fun l=>(local_ l).V
    piece:=fun l i=>((local_ l).piece i).localized
    sheets:=fun l=>(local_ l).sheets
    pos:=fun l=>(local_ l).pos
    uniform:=fun l i=>local_mass (local_ l) i}⟩

variable {V H U:Type} [Group H] {t:Rooted V} {a:Action G V t} {marks:U→H}
include existence in
theorem free_vertex_obstruction (mark:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}) (one:OneEnded ev)
    (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (circle:∀x y,t.Adj x y→(letI:=Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (free:∀v,IsFreeGroup (Fix a v)):False:=by
  obtain ⟨D,non⟩:=BassSerre.CyclicVertex.nonabelian_cylinder_atlas mark wp one tf bad vs es nf circle free
  obtain ⟨S⟩:=sources (A:=D) existence mark one (fun l=>non l.val l.property)
  exact (no_family (A:=D) ⟨mark.letters,mark.all,mark.generates⟩ wp).false S.normalized.some
include existence in
theorem quasiconvex_vertex_obstruction (mark:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}) (one:OneEnded ev)
    (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (circle:∀x y,t.Adj x y→(letI:=Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (vf:∀v,IsVirtuallyFree (Fix a v)) (ambient:MullerSchupp.CenterGeometry.Marking marks) (ι:G→*H) (inj:Function.Injective ι)
    (conv:∀v,∃P,SetConvex (wordDistance ambient) (ι '' (Fix a v:Set G)) P):False:=
  free_vertex_obstruction existence mark wp one tf bad vs es nf circle (BassSerre.CyclicVertex.free_from_quasiconvex ambient ι inj tf vf conv)
#print axioms free_vertex_obstruction
#print axioms quasiconvex_vertex_obstruction
end Relative
end WellNestedWordProblem.RelativeSurfaceMaps
