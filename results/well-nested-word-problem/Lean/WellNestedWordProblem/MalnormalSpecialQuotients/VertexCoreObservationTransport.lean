import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCosetVisibility

/-! Observations on the representative vertex fibres transport
by the same stabilizer cocycle as their finite sheet actions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section
variable {G V Z U : Type} [Group G] [MulAction G V] [MulAction G Z]

variable (obs : Orbit G V → Z → U)

def vertexCoreObservation (v : V) (z : Z) : U :=
  obs (vertexClass G v) ((vertexTransport G v)⁻¹ • z)

private theorem transporter_at_representative (v : V) :
    (vertexTransport G v)⁻¹ • v=(vertexClass G v).out := by
  exact (congrArg ((vertexTransport G v)⁻¹ • ·) (vertex_transport_smul G v).symm).trans (inv_smul_smul _ _)

theorem vertex_core_observation_moves
    (f : ∀ i : Orbit G V,MulAction.stabilizer G i.out →* Equiv.Perm U)
    (visible : V→Z→Prop)
    (invariant : ∀ (g : G) v z,visible (g • v) (g • z)↔visible v z)
    (reads : ∀ (i : Orbit G V) (h : MulAction.stabilizer G i.out) (z : Z),
      visible i.out z → obs i (h.val • z)=f i h (obs i z))
    (g : G) (v : V) (z : Z) (atV : visible v z) :
    vertexCoreObservation obs (g • v) (g • z)=
      vertexSheetAction f g v (vertexCoreObservation obs v z) := by
  let i := vertexClass G v
  let h := vertexCocycle G g v
  let u := (vertexTransport G v)⁻¹ • z
  have here : visible i.out u := by
    have read := (invariant (vertexTransport G v)⁻¹ v z).mpr atV
    rwa [transporter_at_representative] at read
  have step : h.val • u=(vertexTransport G (g • v))⁻¹ • (g • z) := by
    change ((vertexTransport G (g • v))⁻¹*g*vertexTransport G v) •
      ((vertexTransport G v)⁻¹ • z)=_
    rw [mul_smul,smul_inv_smul,mul_smul]
  calc
    _ = obs i ((vertexTransport G (g • v))⁻¹ • (g • z)) :=
      congrArg (fun j=>obs j ((vertexTransport G (g • v))⁻¹ • (g • z))) (vertex_class_smul G g v)
    _ = obs i (h.val • u) := congrArg (obs i) step.symm
    _ = _ := reads i h u here

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.vertex_core_observation_moves
