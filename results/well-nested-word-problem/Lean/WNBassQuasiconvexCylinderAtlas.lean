import WNBassCylinderAtlas
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers
open WellNestedMCFG MullerSchupp.GrammarDifferences MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G H V T U:Type} [Group G] [Group H] {t:Rooted V} {a:Action G V t} {ev:T→G} {marks:U→H}

theorem quasiconvex_cylinder_atlas (mark:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (one:OneEnded ev)
    (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (circle:∀x y,t.Adj x y → (letI:=Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (vf:∀v,IsVirtuallyFree (Fix a v)) (ambient:MullerSchupp.CenterGeometry.Marking marks) (ι:G→*H) (inj:Function.Injective ι)
    (conv:∀v,∃P,SetConvex (wordDistance ambient) (ι '' (Fix a v:Set G)) P):Nonempty (CylinderAtlas G):=
  cylinder_atlas mark wp one tf bad vs es nf circle (free_from_quasiconvex ambient ι inj tf vf conv)

#print axioms quasiconvex_cylinder_atlas
end WellNestedWordProblem.BassSerre.CyclicVertex
