import WellNestedWordProblem.RelativeSurfaceMaps.RelativeTreeExistence
import WellNestedWordProblem.RelativeSurfaceMaps.PoweredSurfaceModels
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Sewing WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam
attribute [local instance] WNPlane.projectInstance
variable {G V J:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)

theorem live_port (o:A.Old) (j:A.Port o):¬IsOfFinOrder (valueAtPort A.domain o.val A.gen j):=by
  intro fin
  let p:A.Inc:=⟨o,j⟩
  let c:=A.target p
  let i:=A.opp p
  let h:=across A.domain o.val j
  let v:=signed (A.sign c i) ((A.root c:G)^A.index p)
  have attached:(valueAtPort A.domain o.val A.gen j:G)=(MulAut.conj h) v:=by
    rw [across_value]
    have eq:=congrArg Subtype.val (A.power c i)
    have coerced:(valueAtPort A.domain c.val A.gen i:G)=v:=by
      cases b:A.sign c i <;> simpa [v,b,signed,index,i] using eq
    exact congrArg (fun x:G=>h*x*h⁻¹) coerced
  have inG:=map_finite (Fix a (A.domain.point o.val)).subtype fin
  change IsOfFinOrder (valueAtPort A.domain o.val A.gen j:G) at inG
  rw [attached] at inG
  have inside:=map_finite (MulAut.conj h).symm.toMonoidHom inG
  change IsOfFinOrder ((MulAut.conj h).symm ((MulAut.conj h) v)) at inside
  rw [MulEquiv.symm_apply_apply] at inside
  have root:IsOfFinOrder ((A.root c:G)^A.index p):=by
    cases b:A.sign c i <;>simpa [v,b,signed,isOfFinOrder_inv_iff] using inside
  exact A.infinite c (root.of_pow (A.positive c i).ne')

/-- Geometric branch of the relative cyclic splitting of a finitely
generated free group: nonorientable vertices and repeated powers in
the marked multiword are allowed. -/
theorem surface_tree [Nontrivial V] [Fintype J] {E:Type} [Fintype E] [DecidableEq E] (basis:G≃*FreeGroup E)
    (marked:A.Center→Prop)
    (valence:∀c,¬marked c→Nontrivial {v:V // t.Adj (A.domain.point c.val) v})
    (surface:∀o:A.Old,PoweredSurfaceModel (valueAtPort A.domain o.val A.gen))
    (p:J→Mark marked) (d:J→ℕ) (covers:Function.Surjective p) (pos:∀j,0<d j)
    (labels:J→G) (sign:J→Bool) (turn:J→G) (conj:∀j,(A.root (p j).val:G)^d j=turn j*signed (sign j) (labels j)*(turn j)⁻¹):
    Nonempty (QuadraticFamily labels):=
  A.relative_tree_family basis marked valence (fun o=>(surface o).quadratic (A.live_port o)) p d covers pos labels sign turn conj
#print axioms surface_tree
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
