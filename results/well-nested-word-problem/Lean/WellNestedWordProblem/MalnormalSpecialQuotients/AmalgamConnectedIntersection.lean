import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.QuotientTree

/-! At a sufficiently large embedding radius, intersections of
thickened pieces in the amalgam quotient come from their original
based intersection. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G W : Type} [Group G] [MulAction G W] {D : Distance W}

theorem matching_thickenings_factor
    (geo : Geodesic D) (medians : HasMedians D) (C K R S : ℕ) (hyp : Rips.FourPoint D C)
    (CK : C≤K) (width : R+S≤K)
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A B : Set W) (cA : Convex D A) (cB : Convex D B) (contact : (A∩B).Nonempty)
    (generated : MulAction.stabilizer G A ⊔ MulAction.stabilizer G B=⊤)
    (safeA : NoShortCarrierMove D G A (2*K)) (safeB : NoShortCarrierMove D G B (2*K))
    {g : G} {x y : W} (nx : ∃ a∈A, D.d x a≤R) (ny : ∃ b∈B, D.d y b≤S) (match_ : g • y=x) :
    ∃ k∈MulAction.stabilizer G A, k⁻¹*g∈MulAction.stabilizer G B := by
  obtain ⟨a,ha,first⟩ := nx
  obtain ⟨b,hb,last⟩ := ny
  have cost : D.d a (g • b)≤K := by
    have tail : D.d x (g • b)≤S := by rw [←match_,isometric g y b]; exact last
    have start : D.d a x≤R := (D.symm a x).le.trans first
    exact (D.triangle a x (g • b)).trans ((Nat.add_le_add start tail).trans width)
  have convex (t : Node (G := G) A B) : Convex D (carrier A B t) := by
    rcases every_node A B t with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact convex_translate_of_isometric isometric cA h
    · exact convex_translate_of_isometric isometric cB h
  have connected := (connected_carrier_amalgam_nerve A B generated).preconnected
  have far := separated_turns_of_no_short_carrier_moves isometric A B K safeA safeB
  have readA : a∈carrier A B (left A B (1:G)) := by
    change a∈(1:G) • A
    rwa [one_smul]
  obtain same | ⟨k,aligned|reversed⟩ := close_carriers_are_adjacent geo medians C K CK hyp
    (carrier A B) connected convex (incident_carriers_intersect A B contact) far readA
    (show g • b∈carrier A B (right A B g) from Set.smul_mem_smul_set hb) cost
  · exact (Bool.noConfusion (congrArg (fun z : Node (G := G) A B => z.val.1) same))
  · have left : (1:G) • A=k • A := congrArg (fun z : Node (G := G) A B => z.val.2) aligned.1
    have right : g • B=k • B := congrArg (fun z : Node (G := G) A B => z.val.2) aligned.2
    refine ⟨k,?_,?_⟩
    · exact left.symm.trans (one_smul ..)
    · change (k⁻¹*g) • B=B
      rw [mul_smul,right,inv_smul_smul]
  · exact (Bool.noConfusion (congrArg (fun z : Node (G := G) A B => z.val.1) reversed.1))

theorem exact_intersection_of_thickened_amalgam_pieces
    (geo : Geodesic D) (medians : HasMedians D) (C K R S : ℕ) (hyp : Rips.FourPoint D C)
    (CK : C≤K) (width : R+S≤K)
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A B U V : Set W) (cvA : Convex D A) (cvB : Convex D B) (contact : (A∩B).Nonempty)
    (generated : MulAction.stabilizer G A ⊔ MulAction.stabilizer G B=⊤)
    (safeA : NoShortCarrierMove D G A (2*K)) (safeB : NoShortCarrierMove D G B (2*K))
    (nearA : ∀ x∈U, ∃ a∈A, D.d x a≤R) (nearB : ∀ y∈V, ∃ b∈B, D.d y b≤S)
    (moveA : ∀ g∈MulAction.stabilizer G A, ∀ x∈U, g • x∈U)
    (moveB : ∀ g∈MulAction.stabilizer G B, ∀ y∈V, g • y∈V) :
    let z := vertex (V := W) G
    z '' U ∩ z '' V = z '' (U∩V) := by
  let z := vertex (V := W) G
  refine Set.Subset.antisymm ?_ (by
    rintro b ⟨a,⟨hU,hV⟩,rfl⟩
    exact ⟨⟨a,hU,rfl⟩,⟨a,hV,rfl⟩⟩)
  rintro b ⟨⟨x,hx,readX⟩,⟨y,hy,readY⟩⟩
  have same : z x=z y := readX.trans readY.symm
  obtain ⟨g,motion⟩ := Quotient.exact same
  obtain ⟨k,fixA,fixB⟩ := matching_thickenings_factor geo medians C K R S hyp CK width isometric
    A B cvA cvB contact generated safeA safeB (nearA x hx) (nearB y hy) motion
  let w := k⁻¹ • x
  have move : (k⁻¹*g) • y=w := by
    rw [mul_smul,show g • y=x from motion]
  refine ⟨w,⟨moveA k⁻¹ ((MulAction.stabilizer G A).inv_mem fixA) x hx,
    move ▸ moveB (k⁻¹*g) fixB y hy⟩,?_⟩
  exact (vertex_smul k⁻¹ x).trans readX

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.exact_intersection_of_thickened_amalgam_pieces
