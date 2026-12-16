import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.EmbeddedCarrierThickenings

/-! The finite cover cuts down the two actual stabilizers. Their
join acts on the new tree of carriers inside the old development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {G W I J : Type} [Group G] [MulAction G W] {D : Distance W}

def carrierJoin (A B : Set W) (N : Subgroup G) : Subgroup G :=
  (MulAction.stabilizer G A ⊓ N) ⊔ (MulAction.stabilizer G B ⊓ N)

theorem carrier_join_le (A B : Set W) (N : Subgroup G) : carrierJoin A B N≤N :=
  sup_le inf_le_right inf_le_right

theorem carrier_join_generated (A B : Set W) (N : Subgroup G) :
    let H := carrierJoin A B N
    letI := MulAction.compHom W H.subtype
    MulAction.stabilizer H A ⊔ MulAction.stabilizer H B=⊤ := by
  let H := carrierJoin A B N
  let _ := MulAction.compHom W H.subtype
  let L := MulAction.stabilizer H A ⊔ MulAction.stabilizer H B
  have generated : H≤L.map H.subtype := by
    apply sup_le
    · intro g hg
      let a : H := ⟨g,(show MulAction.stabilizer G A ⊓ N≤H from le_sup_left) hg⟩
      have ha : a∈MulAction.stabilizer H A := hg.1
      exact ⟨a,(show MulAction.stabilizer H A≤L from le_sup_left) ha,rfl⟩
    · intro g hg
      let b : H := ⟨g,(show MulAction.stabilizer G B ⊓ N≤H from le_sup_right) hg⟩
      have hb : b∈MulAction.stabilizer H B := hg.1
      exact ⟨b,(show MulAction.stabilizer H B≤L from le_sup_right) hb,rfl⟩
  apply top_unique
  intro h _
  obtain ⟨g,hg,eq⟩ := generated h.property
  exact (H.subtype_injective eq) ▸ hg

/-- Two convex based carriers with cocompact stabilizers and
separable stabilizer products give a quasiconvex tree of carriers
after a finite normal refinement. -/
theorem finite_cover_with_carrier_amalgam [Finite I] [Finite J]
    (geo : Geodesic D) (medians : HasMedians D) (C : ℕ) (hyp : Rips.FourPoint D C)
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (w : W) (R : ℕ), {x | D.d x w≤R}.Finite)
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (A B : Set W) (cvA : Convex D A) (cvB : Convex D B) (contact : (A∩B).Nonempty)
    (u : I→W) (v : J→W)
    (bankA : orbitBank (MulAction.stabilizer G A) u=A)
    (bankB : orbitBank (MulAction.stabilizer G B) v=B)
    (sepA : SubsetSeparable ((MulAction.stabilizer G A : Set G)*(MulAction.stabilizer G A : Set G)))
    (sepB : SubsetSeparable ((MulAction.stabilizer G B : Set G)*(MulAction.stabilizer G B : Set G)))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ M : Subgroup G, M≤N.toSubgroup →
        let H := carrierJoin A B M
        letI := MulAction.compHom W H.subtype
        (incidence (G := H) A B).IsTree ∧
        SetConvex D (⋃ t : Node (G := H) A B, carrier A B t) (10*C) := by
  obtain ⟨N₁,below,shortA⟩ := finite_cover_for_no_short_carrier_moves
    isometric proper free (MulAction.stabilizer G A) u (2*C) sepA given
  obtain ⟨N₂,below₂,shortB⟩ := finite_cover_for_no_short_carrier_moves
    isometric proper free (MulAction.stabilizer G B) v (2*C) sepB N₁
  refine ⟨N₂,below₂.trans below,?_⟩
  intro M small
  let H := carrierJoin A B M
  let _ := MulAction.compHom W H.subtype
  have act_iso (g : H) (x y : W) : D.d (g • x) (g • y)=D.d x y := isometric g.val x y
  have safeA : NoShortCarrierMove D H A (2*C) := by
    intro g x hx y hy close
    have member : g.val∈N₁.toSubgroup := below₂ (small (carrier_join_le A B M g.property))
    exact shortA g.val member x (bankA.symm ▸ hx) y (bankA.symm ▸ hy) close
  have safeB : NoShortCarrierMove D H B (2*C) := by
    intro g x hx y hy close
    have member : g.val∈N₂.toSubgroup := small (carrier_join_le A B M g.property)
    exact shortB g.val member x (bankB.symm ▸ hx) y (bankB.symm ▸ hy) close
  exact carrier_amalgam_is_tree_and_quasiconvex geo medians C hyp act_iso A B cvA cvB contact
    (carrier_join_generated A B M) safeA safeB

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.finite_cover_with_carrier_amalgam
