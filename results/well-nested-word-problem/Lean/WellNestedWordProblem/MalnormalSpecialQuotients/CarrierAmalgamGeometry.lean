import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamNerve

/-! An embedded metric neighbourhood separates the two ends of a
turn in the carrier nerve. The resulting nerve is a tree, and its
union in the ambient metric is uniformly quasiconvex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {G W : Type} [Group G] [MulAction G W] {D : Distance W}

def NoShortCarrierMove (D : Distance W) (G : Type) [Group G] [MulAction G W]
    (A : Set W) (R : ℕ) : Prop :=
  ∀ g : G, ∀ x∈A, ∀ y∈A, D.d x (g • y)≤R → g • A=A

theorem distinct_translates_far (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A : Set W) (R : ℕ) (safe : NoShortCarrierMove D G A R) {g h : G}
    (different : g • A≠h • A) {x y : W} (hx : x∈g • A) (hy : y∈h • A) :
    R<D.d x y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  by_contra! close
  have norm := isometric g⁻¹ (g • u) (h • v)
  rw [inv_smul_smul,←mul_smul] at norm
  have together := safe (g⁻¹*h) u hu v hv (norm.trans_le close)
  rw [mul_smul] at together
  have compare := congrArg (fun S : Set W => g • S) together
  rw [smul_inv_smul] at compare
  exact different compare.symm

theorem convex_translate_of_isometric (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    {A : Set W} (cv : Convex D A) (g : G) : Convex D (g • A) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ z between
  let w := g⁻¹ • z
  have eq : g • w=z := smul_inv_smul _ _
  have left := isometric g a w
  have right := isometric g w b
  rw [eq] at left right
  have mid : w∈A := cv a ha b hb w (by rw [←left,←right,←isometric g a b]; exact between)
  exact eq ▸ Set.smul_mem_smul_set mid

theorem separated_turns_of_no_short_carrier_moves
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A B : Set W) (C : ℕ)
    (safeA : NoShortCarrierMove D G A (2*C)) (safeB : NoShortCarrierMove D G B (2*C)) :
    SeparatedCarrierTurns D C (incidence (G := G) A B) (carrier A B) := by
  intro i j k e f distinct a ha b hb
  rcases e with ⟨g,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rcases f with ⟨h,⟨initial,finish⟩|⟨initial,rfl⟩⟩
    · exact (Bool.noConfusion (congrArg (fun t : Node (G := G) A B => t.val.1) initial))
    · exact distinct_translates_far isometric A (2*C) safeA
        (fun eq => distinct (Subtype.ext (Prod.ext rfl eq))) ha.1 hb.2
  · rcases f with ⟨h,⟨initial,rfl⟩|⟨initial,finish⟩⟩
    · exact distinct_translates_far isometric B (2*C) safeB
        (fun eq => distinct (Subtype.ext (Prod.ext rfl eq))) ha.1 hb.2
    · exact (Bool.noConfusion (congrArg (fun t : Node (G := G) A B => t.val.1) initial))

theorem carrier_amalgam_is_tree_and_quasiconvex
    (geo : Geodesic D) (medians : HasMedians D) (C : ℕ) (hyp : Rips.FourPoint D C)
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A B : Set W) (cA : Convex D A) (cB : Convex D B) (contact : (A∩B).Nonempty)
    (generated : MulAction.stabilizer G A ⊔ MulAction.stabilizer G B=⊤)
    (safeA : NoShortCarrierMove D G A (2*C)) (safeB : NoShortCarrierMove D G B (2*C)) :
    (incidence (G := G) A B).IsTree ∧
      SetConvex D (⋃ t : Node (G := G) A B, carrier A B t) (10*C) := by
  have convex (t : Node (G := G) A B) : Convex D (carrier A B t) := by
    rcases every_node A B t with ⟨g,rfl⟩|⟨g,rfl⟩
    · exact convex_translate_of_isometric isometric cA g
    · exact convex_translate_of_isometric isometric cB g
  have far := separated_turns_of_no_short_carrier_moves isometric A B C safeA safeB
  have connected := connected_carrier_amalgam_nerve A B generated
  exact ⟨⟨connected,acyclic_of_separated_carrier_turns geo medians C hyp
    (carrier A B) convex (incident_carriers_intersect A B contact) far⟩,
    union_quasiconvex_of_connected_carrier_nerve geo medians C hyp (carrier A B)
      connected.preconnected convex (incident_carriers_intersect A B contact) far⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.carrier_amalgam_is_tree_and_quasiconvex
