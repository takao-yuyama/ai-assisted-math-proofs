import WellNestedWordProblem.MalnormalSpecialQuotients.TreeEdgeOrbits
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Choose a transporter from the representative of each vertex orbit.
The stabilizer-valued transport produces a sheet cocycle with the
chosen homomorphism on every representative stabilizer. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section

variable {G V A : Type} [Group G] [MulAction G V]
variable (G)

def vertexClass (v : V) : Orbit G V := ⟦v⟧

theorem vertex_class_smul (g : G) (v : V) : vertexClass G (g • v) = vertexClass G v :=
  Quotient.sound ⟨g,rfl⟩

private theorem orbit_transport_exists (v : V) :
    ∃ g : G, g • (vertexClass G v).out = v :=
  Quotient.exact (Quotient.out_eq (vertexClass G v)).symm

def vertexTransport (v : V) : G :=
  (orbit_transport_exists G v).choose

theorem vertex_transport_smul (v : V) : vertexTransport G v • (vertexClass G v).out = v :=
  (orbit_transport_exists G v).choose_spec

private theorem moved_representative (g : G) (v : V) :
    vertexTransport G (g • v) • (vertexClass G v).out = g • v := by
  calc
    vertexTransport G (g • v) • (vertexClass G v).out =
        vertexTransport G (g • v) • (vertexClass G (g • v)).out := by rw [vertex_class_smul]
    _ = g • v := vertex_transport_smul G (g • v)

def vertexCocycle (g : G) (v : V) : MulAction.stabilizer G (vertexClass G v).out :=
  ⟨(vertexTransport G (g • v))⁻¹*g*vertexTransport G v,by
    change ((vertexTransport G (g • v))⁻¹*g*vertexTransport G v) • (vertexClass G v).out = _
    calc
      ((vertexTransport G (g • v))⁻¹*g*vertexTransport G v) • (vertexClass G v).out =
          (vertexTransport G (g • v))⁻¹ • (g • v) := by
        rw [mul_smul,mul_smul,vertex_transport_smul]
      _ = (vertexClass G v).out :=
        (congrArg ((vertexTransport G (g • v))⁻¹ • ·) (moved_representative G g v).symm).trans
          (inv_smul_smul _ _)⟩

variable {G} [Group A]
variable (f : ∀ i : Orbit G V, MulAction.stabilizer G i.out →* A)

def vertexSheetAction (g : G) (v : V) : A :=
  f (vertexClass G v) (vertexCocycle G g v)

theorem vertex_sheet_action_one (v : V) : vertexSheetAction f 1 v = 1 := by
  have eq : vertexCocycle G 1 v = 1 := by
    apply Subtype.ext
    change (vertexTransport G ((1:G) • v))⁻¹*1*vertexTransport G v = 1
    rw [one_smul,mul_one,inv_mul_cancel]
  rw [vertexSheetAction,eq,map_one]

private theorem read_cocycle_at_equal_indices {i j : Orbit G V} (same : i = j)
    (x : MulAction.stabilizer G i.out) (y : MulAction.stabilizer G j.out) (eq : x.val = y.val) :
    f i x = f j y := by
  subst j
  exact congrArg (f i) (Subtype.ext eq)

theorem vertex_sheet_action_mul (g h : G) (v : V) :
    vertexSheetAction f (g*h) v = vertexSheetAction f g (h • v)*vertexSheetAction f h v := by
  let i := vertexClass G v
  have class_eq := vertex_class_smul G h v
  let k := vertexCocycle G g (h • v)
  let l : MulAction.stabilizer G i.out :=
    ⟨k.val,congrArg (fun j : Orbit G V => k.val ∈ MulAction.stabilizer G j.out) class_eq |>.mp k.property⟩
  have eq : vertexSheetAction f g (h • v) = f i l :=
    read_cocycle_at_equal_indices f class_eq k l rfl
  rw [eq,vertexSheetAction,vertexSheetAction,←map_mul]
  congr 1
  apply Subtype.ext
  change (vertexTransport G ((g*h) • v))⁻¹*(g*h)*vertexTransport G v =
    ((vertexTransport G (g • (h • v)))⁻¹*g*vertexTransport G (h • v))*
      ((vertexTransport G (h • v))⁻¹*h*vertexTransport G v)
  rw [mul_smul]
  group

theorem vertex_cocycle_of_fixed {g : G} {v : V} (fix : g • v = v) :
    (vertexCocycle G g v).val = (vertexTransport G v)⁻¹*g*vertexTransport G v := by
  change (vertexTransport G (g • v))⁻¹*g*vertexTransport G v = _
  rw [fix]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.vertex_sheet_action_mul
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.vertex_cocycle_of_fixed
