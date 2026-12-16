import WNGeometryDirectionAction
import WNMedianPretreeGates

/-! A symmetry of the boundary induces one on each invariant cut quotient.
It preserves the distinguished gate at a fixed edge and cannot invert edges. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X] [CompactSpace X]
variable {R : Setoid X} {above : finiteCutSetoid X ≤ R}

omit [ConnectedSpace X] [CompactSpace X] in
private theorem pointImage_finiteInterval (f : X ≃ₜ X) {a b : Completion X}
    (finite : (pretree (X := X)).finiteInterval.r a b) :
    (pretree (X := X)).finiteInterval.r (pointImage f a) (pointImage f b) := by
  change (Point.interval toward (pointImage f a) (pointImage f b)).Finite
  rw [← image_interval]
  exact finite.image _

theorem lifted_equivariant (f : X ≃ₜ X) (invariant : ∀ ⦃x y⦄, R.r x y → R.r (f x) (f y))
    {u v : Completion X} (related : (lifted R above).r u v) :
    (lifted R above).r (pointImage f u) (pointImage f v) := by
  obtain ⟨x, y, ux, vy, xy⟩ := related
  exact ⟨f x, f y, pointImage_boundaryPoint f x ▸ pointImage_finiteInterval f ux,
    pointImage_boundaryPoint f y ▸ pointImage_finiteInterval f vy, invariant xy⟩

def quotientPointImage (f : X ≃ₜ X) (invariant : ∀ ⦃x y⦄, R.r x y → R.r (f x) (f y)) :
    Quotient (lifted R above) → Quotient (lifted R above) :=
  Quotient.map (pointImage f) (fun {_ _} h => lifted_equivariant f invariant h)

variable {G : Type*} [Group G] (β : G →* X ≃ₜ X)
variable (invariant : ∀ g x y, R.r x y → R.r (β g x) (β g y))

@[instance_reducible] noncomputable def quotientAction : MulAction G (Quotient (lifted R above)) where
  smul g := quotientPointImage (β g) (fun {_ _} h => invariant g _ _ h)
  one_smul v := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep v
    apply congrArg (Quotient.mk (lifted R above))
    rw [map_one, pointImage_one]
  mul_smul g h v := by
    obtain ⟨v, rfl⟩ := Quotient.exists_rep v
    apply congrArg (Quotient.mk (lifted R above))
    rw [map_mul, pointImage_mul]

noncomputable abbrev quotientMove : G → Quotient (lifted R above) → Quotient (lifted R above) :=
  (quotientAction (above := above) β invariant).toSMul.smul

local notation "σ" => quotientMove (above := above) β invariant

theorem quotientMove_injective (g : G) : Function.Injective (σ g) := by
  let _ := quotientAction (above := above) β invariant
  exact MulAction.injective g

theorem quotientMove_one (a : Quotient (lifted R above)) : σ 1 a = a := by
  let _ := quotientAction (above := above) β invariant
  exact one_smul G a

theorem quotientMove_mul (g h : G) (a : Quotient (lifted R above)) : σ (g * h) a = σ g (σ h a) := by
  let _ := quotientAction (above := above) β invariant
  exact mul_smul g h a

@[simp] theorem quotientAction_mk (g : G) (v : Completion X) :
    σ g (Quotient.mk (lifted R above) v) = Quotient.mk (lifted R above) (pointImage (β g) v) := rfl

theorem quotientAction_boundary (g : G) (x : X) :
    σ g (Quotient.mk (lifted R above) (boundaryPoint x)) =
      Quotient.mk (lifted R above) (boundaryPoint (β g x)) := by
  rw [quotientAction_mk, pointImage_boundaryPoint]

variable (full : (pretree (X := X)).Full (lifted R above))
local notation "M" => (pretree (X := X))
local notation "L" => lifted R above
local notation "Q" => MedianPretree.quotient M L full

theorem quotientAction_interval (g : G) (a b : Quotient L) :
    (σ g) '' (Q).interval a b = (Q).interval (σ g a) (σ g b) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  rw [quotientAction_mk β invariant, quotientAction_mk β invariant,
    (M).quotient_interval, (M).quotient_interval, image_image]
  change (fun v => Quotient.mk L (pointImage (β g) v)) '' Point.interval toward a b =
    Quotient.mk L '' Point.interval toward (pointImage (β g) a) (pointImage (β g) b)
  rw [← image_interval, image_image]

theorem quotientAction_adj (g : G) {a b : Quotient L} (edge : (Q).graph.Adj a b) :
    (Q).graph.Adj (σ g a) (σ g b) := by
  refine ⟨(quotientMove_injective β invariant g).ne edge.1, ?_⟩
  rw [← quotientAction_interval β invariant full]
  rintro _ ⟨v, hv, rfl⟩
  exact (edge.2 hv).imp (congrArg (σ g)) (congrArg (σ g))

theorem quotientAction_gate (g : G) {a b : Quotient L} {p : Completion X}
    (gate : (M).Gate L a b p) : (M).Gate L (σ g a) (σ g b) (pointImage (β g) p) := by
  refine ⟨?_, fun x y hx hy => ?_⟩
  · rw [← quotientAction_mk β invariant, gate.1]
  let f := pointEquiv (β g)
  obtain ⟨u, rfl⟩ := f.surjective x
  obtain ⟨v, rfl⟩ := f.surjective y
  change σ g (Quotient.mk L u) = σ g a at hx
  change σ g (Quotient.mk L v) = σ g b at hy
  exact pointImage_between (β g) (gate.2 u v ((quotientMove_injective β invariant g) hx) ((quotientMove_injective β invariant g) hy))

theorem quotientAction_no_inversion (g : G) {a b : Quotient L} (edge : (Q).graph.Adj a b)
    (ha : σ g a = b) (hb : σ g b = a) : False := by
  have base := finiteInterval_le_lifted R above
  rcases (M).gate_of_adjacent_classes L full Point.complete_directions edge with ⟨p, gate⟩ | ⟨p, gate⟩
  · have moved := quotientAction_gate β invariant g gate
    rw [ha, hb] at moved
    exact (M).gates_exclusive L full base edge gate moved
  · have moved := quotientAction_gate β invariant g gate
    rw [ha, hb] at moved
    exact (M).gates_exclusive L full base edge moved gate

theorem quotientAction_gate_fixed (g : G) {a b : Quotient L} {p : Completion X}
    (gate : (M).Gate L a b p) (ha : σ g a = a) (hb : σ g b = b) :
    pointImage (β g) p = p := by
  have moved := quotientAction_gate β invariant g gate
  rw [ha, hb] at moved
  exact (M).gate_unique L moved gate

#print axioms quotientAction_boundary
#print axioms quotientAction_interval
#print axioms quotientAction_adj
#print axioms quotientAction_no_inversion
#print axioms quotientAction_gate_fixed

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
