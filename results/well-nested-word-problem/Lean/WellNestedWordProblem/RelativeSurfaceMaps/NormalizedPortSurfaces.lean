import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedPortCharts
import WellNestedWordProblem.RelativeSurfaceMaps.PantsRowsSurface

/-! Reading a normalized pants marking in the actual port coordinates
gives an orientable or nonorientable powered surface model there. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon

variable {L G H I J : Type} [Group L] [Group G] [Group H]
variable {f : L →* G} {r : I → L} {u : J → G} {v : J → H}

private def BoundaryLabels.transport (c : BoundaryLabels f r u) (e : G ≃* H)
    (turn : J → H) (reads : ∀ j, e (u j) = turn j * v j * (turn j)⁻¹) :
    BoundaryLabels (e.toMonoidHom.comp f) r v where
  port := c.port
  onto := c.onto
  degree := c.degree
  positive := c.positive
  sign := c.sign
  turn j := e (c.turn j) * turn j
  reads j := by
    have same : e (signed (c.sign j) (u j)) =
        turn j * signed (c.sign j) (v j) * (turn j)⁻¹ := by
      cases c.sign j
      · simp only [signed,Bool.false_eq_true,ite_false,map_inv,reads,mul_inv_rev,inv_inv,mul_assoc]
      · simpa only [signed,ite_true] using reads j
    change e (f (r (c.port j) ^ c.degree j)) = _
    rw [c.reads,map_mul,map_mul,map_inv,same]
    group

theorem PoweredSurfaceModel.transport_marking (M : PoweredSurfaceModel u) (e : G ≃* H)
    (turn : J → H) (reads : ∀ j, e (u j) = turn j * v j * (turn j)⁻¹) :
    PoweredSurfaceModel v := by
  cases M with
  | orientable g b m l =>
    let L := l.transport e turn reads
    refine .orientable g b (m.transportGroup e) {
      port := L.port
      onto := L.onto
      degree := L.degree
      positive := L.positive
      sign := L.sign
      turn := L.turn
      reads j := ?_ }
    change (m.transportGroup e).generators.boundary (L.port j) ^ L.degree j = _
    rw [Model.transport_boundary,←map_pow]
    exact L.reads j
  | nonorientable g b f l =>
    exact .nonorientable g b (f.trans e) (l.transport e turn reads)

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance

variable {G V E : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {A : Atlas a} {o : A.Old}

theorem NormalizedPortChart.pants_model (C : NormalizedPortChart A o E)
    (pants : PantsRows C.word) : PoweredSurfaceModel (A.rim o) := by
  have read (p : A.Port o) : C.chart.basis (eval (C.word p)) =
      C.chart.turn p * A.rim o p * (C.chart.turn p)⁻¹ := by
    rw [← value_eq]
    exact C.chart.reads p
  have nonzero (p : A.Port o) : eval (C.word p) ≠ 1 := by
    intro zero
    apply A.live_port o p
    have one := read p
    rw [zero,map_one] at one
    have key := congrArg (fun x : Fix a (A.domain.point o.val) => (C.chart.turn p)⁻¹ * x * C.chart.turn p) one
    have dead : A.rim o p = 1 := by
      simpa only [mul_assoc,mul_one,inv_mul_cancel_left,mul_inv_cancel_right,inv_mul_cancel] using key.symm
    change IsOfFinOrder (A.rim o p)
    rw [dead]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩
  exact (Pants.powered_model C.word nonzero C.nonsplit pants).transport_marking C.chart.basis C.chart.turn read

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PoweredSurfaceModel.transport_marking
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.NormalizedPortChart.pants_model
