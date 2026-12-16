import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds

/-! A point near two intersecting convex carriers is near their
intersection. The estimate is uniform in the two carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V} {A B : Set V}

theorem gate_nonexpansive {x y a b : V} (xa : Gate D A x a) (yb : Gate D A y b) :
    D.d a b≤D.d x y := by
  have xB := xa.2 b yb.1
  have yA := yb.2 a xa.1
  have xB' := D.triangle x y b
  have yA' := D.triangle y x a
  rw [D.symm y x] at yA'
  rw [D.symm b a] at yA
  omega

/-- Two meeting convex carriers have controlled intersection in
every pair of metric neighbourhoods. -/
theorem near_intersection_of_meeting_carriers (cvB : Convex D B) (gateA : Gated D A)
    (contact : (A∩B).Nonempty) {x : V} {R S : ℕ}
    (nearA : ∃ a∈A, D.d x a≤R) (nearB : ∃ b∈B, D.d x b≤S) :
    ∃ p∈A∩B, D.d x p≤R+S := by
  obtain ⟨u,hu,hdu⟩ := nearA
  obtain ⟨v,hv,hdv⟩ := nearB
  obtain ⟨w,hwA,hwB⟩ := contact
  obtain ⟨a,xa⟩ := gateA x
  obtain ⟨b,vb⟩ := gateA v
  have hB : b∈B := gate_preserves_convex_side cvB vb hwA hv hwB
  have left : D.d x a≤R := by
    have eq := xa.2 u hu
    omega
  have right : D.d a b≤S := (gate_nonexpansive xa vb).trans hdv
  exact ⟨b,⟨vb.1,hB⟩,(D.triangle x a b).trans (Nat.add_le_add left right)⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.near_intersection_of_meeting_carriers
