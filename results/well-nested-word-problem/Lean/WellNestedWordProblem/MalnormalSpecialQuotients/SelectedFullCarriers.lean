import WellNestedWordProblem.MalnormalSpecialQuotients.SelectedCarrierForest

/-! Peripheral fullness in the selected attachment forest. A black
fixed carrier is joined to the peripheral elevation once their common
geodesic line can be realized by an actual attachment. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex SimpleGraph
noncomputable section

variable {G V A B : Type} [Group G] [MulAction G V] [MulAction G A] [MulAction G B]
variable {D : Distance V} {C Q M : ℕ} (d : Arrangement D A B C Q M)
variable (X : SimpleGraph (A ⊕ B))
variable (move : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v))

include move in
private theorem selected_moved (g : G) {u v : A ⊕ B} (seen : X.Reachable u v) :
    X.Reachable (g • u) (g • v) :=
  seen.map (show X →g X from ⟨(g • ·),fun h => move g h⟩)

include move in
/-- The deck stabilizer of a component defined by actual attachments. -/
def selectedStabilizer (root : A ⊕ B) : Subgroup G where
  carrier := {g | X.Reachable root (g • root)}
  one_mem' := by simp
  mul_mem' hg hh := by
    change X.Reachable _ (_ • _) at hg hh ⊢
    rw [mul_smul]
    exact hg.trans (selected_moved X move _ hh)
  inv_mem' {g} hg := by
    change X.Reachable _ (_ • _) at hg ⊢
    simpa only [inv_smul_smul] using (selected_moved X move g⁻¹ hg).symm

include move in
theorem selected_stabilizer_contains_red {root : A ⊕ B} (Y : B)
    (path : X.Reachable root (.inr Y)) :
    MulAction.stabilizer G Y ≤ selectedStabilizer X move root := by
  intro g h
  have shifted := selected_moved X move g path
  have fixed : g • (Sum.inr Y : A ⊕ B) = Sum.inr Y := congrArg Sum.inr h
  rw [fixed] at shifted
  exact path.trans shifted.symm

include move in
/-- Infinite peripheral intersection detects the actual red vertex in
the selected attachment component. -/
theorem selected_component_reaches_red (e : Equivariant (G := G) d) (included : X ≤ carrierGraph d)
    (geo : Geodesic D) (hyp : Rips.FourPoint D C) (o : V)
    (iso : ∀ g : G, ∀ x y : V, D.d (g • x) (g • y) = D.d x y)
    (proper : ∀ R : ℕ, {x : V | D.d o x ≤ R}.Finite)
    (properOrbit : ∀ R : ℕ, {g : G | D.d o (g • o) ≤ R}.Finite)
    (largeM : 2*(Q+4*C) ≤ M) (N : ℕ)
    (spread : ∀ a b, a ≠ b → ∀ x ∈ d.black a, ∀ y ∈ d.black b,
      2*allowance C Q M+max N (3*C) < D.d x y)
    (overlap : ∀ a b, a ≠ b → OverlapBound D (d.red a) (d.red b) (Q+8*C) N)
    (nonemptyBlack : ∀ a, (d.black a).Nonempty)
    (blackConv : ∀ a, ∀ p : Arc D, p.first ∈ d.black a → p.last ∈ d.black a → ∀ i ≤ p.n, p.v i ∈ d.black a)
    (redSuper : ∀ b, ContainsLines D (d.red b))
    (cosets : ∀ b c : B, Infinite (MulAction.stabilizer G b ⊓ MulAction.stabilizer G c : Subgroup G) → b = c)
    (coBlack : ∀ a, ∃ r : ℕ, d.black a ⊆ orbitNear (D := D) o (MulAction.stabilizer G a) r)
    (coRed : ∀ b, ∃ r : ℕ, d.red b ⊆ orbitNear (D := D) o (MulAction.stabilizer G b) r)
    (attach : ∀ a b, (∃ p : Line D, ∀ i, p.atIndex i ∈ d.black a ∩ d.red b) → X.Adj (.inl a) (.inr b))
    (a : A) (Y : B) (py : (d.red Y).Nonempty)
    (big : Infinite (MulAction.stabilizer G Y ⊓ selectedStabilizer X move (.inl a) : Subgroup G)) :
    X.Reachable (.inl a) (.inr Y) := by
  let P := MulAction.stabilizer G Y
  let L := P ⊓ selectedStabilizer X move (.inl a)
  let root : A ⊕ B := .inl a
  obtain ⟨x,hx⟩ := nonemptyBlack a
  obtain ⟨y,hy⟩ := py
  let R := D.d x y
  have forest : (carrierGraph d).IsAcyclic := incidence_forest d geo hyp
  have stable (g : L) : X.Reachable root (g.val • root) := g.property.2
  have bound (g : L) : X.dist root (g.val • root) ≤ 2*(2*(R+8*C)+4) := by
    have same : g.val • Y = Y := g.property.1
    have gy : g.val • y ∈ d.red Y := same ▸ e.red g.val Y y hy
    rw [forest_subgraph_distance forest included (stable g)]
    exact incidence_distance d largeM N spread overlap geo hyp Y R x (g.val • x) hx
      (e.black _ _ _ hx) ⟨y,hy,le_rfl⟩ ⟨g.val • y,gy,(iso _ _ _).le⟩
      ((stable g).map (Hom.ofLE included))
  have selected_forest : X.IsAcyclic := by
    intro v p cycle
    exact forest (p.mapLe included) (cycle.mapLe included)
  obtain ⟨node,seen,fix⟩ := TreeCenter.fixed_in_component (G := L) X selected_forest
    (fun g _ _ h => move g.val h) (fun g v h => by cases v <;> exact included h)
    root _ bound stable
  have sub {H : Subgroup G} (inc : L ≤ H) : Infinite H :=
    Infinite.of_injective (Subgroup.inclusion inc) (Subgroup.inclusion_injective inc)
  cases node with
  | inl b =>
    let H := MulAction.stabilizer G b
    have large : Infinite (H ⊓ P : Subgroup G) := sub (fun g hg => ⟨Sum.inl.inj (fix ⟨g,hg⟩),hg.1⟩)
    obtain ⟨r,hr⟩ := coBlack b
    obtain ⟨s,hs⟩ := coRed Y
    have line := convex_intersection_contains_line o iso properOrbit proper geo C Q hyp H P large
      (d.black b) (d.red Y) (nonemptyBlack b) ⟨y,hy⟩
      (fun g h x hx => by have eq : g • b = b := h; exact eq ▸ e.black g b x hx)
      (fun g h x hx => by have eq : g • Y = Y := h; exact eq ▸ e.red g Y x hx)
      (blackConv b) (d.red_convex Y) (redSuper Y) r s hr hs
    exact seen.trans (attach _ _ line).reachable
  | inr b =>
    have eq : b = Y := cosets b Y (sub (fun g hg => ⟨Sum.inr.inj (fix ⟨g,hg⟩),hg.1⟩))
    exact eq ▸ seen

include move in
/-- An infinite peripheral intersection forces the whole peripheral
stabilizer into the stabilizer of an actual component. -/
theorem selected_component_full (e : Equivariant (G := G) d) (included : X ≤ carrierGraph d)
    (geo : Geodesic D) (hyp : Rips.FourPoint D C) (o : V)
    (iso : ∀ g : G, ∀ x y : V, D.d (g • x) (g • y) = D.d x y)
    (proper : ∀ R : ℕ, {x : V | D.d o x ≤ R}.Finite)
    (properOrbit : ∀ R : ℕ, {g : G | D.d o (g • o) ≤ R}.Finite)
    (largeM : 2*(Q+4*C) ≤ M) (N : ℕ)
    (spread : ∀ a b, a ≠ b → ∀ x ∈ d.black a, ∀ y ∈ d.black b,
      2*allowance C Q M+max N (3*C) < D.d x y)
    (overlap : ∀ a b, a ≠ b → OverlapBound D (d.red a) (d.red b) (Q+8*C) N)
    (nonemptyBlack : ∀ a, (d.black a).Nonempty)
    (blackConv : ∀ a, ∀ p : Arc D, p.first ∈ d.black a → p.last ∈ d.black a → ∀ i ≤ p.n, p.v i ∈ d.black a)
    (redSuper : ∀ b, ContainsLines D (d.red b))
    (cosets : ∀ b c : B, Infinite (MulAction.stabilizer G b ⊓ MulAction.stabilizer G c : Subgroup G) → b = c)
    (coBlack : ∀ a, ∃ r : ℕ, d.black a ⊆ orbitNear (D := D) o (MulAction.stabilizer G a) r)
    (coRed : ∀ b, ∃ r : ℕ, d.red b ⊆ orbitNear (D := D) o (MulAction.stabilizer G b) r)
    (attach : ∀ a b, (∃ p : Line D, ∀ i, p.atIndex i ∈ d.black a ∩ d.red b) → X.Adj (.inl a) (.inr b))
    (a : A) (Y : B) (py : (d.red Y).Nonempty)
    (big : Infinite (MulAction.stabilizer G Y ⊓ selectedStabilizer X move (.inl a) : Subgroup G)) :
    MulAction.stabilizer G Y ≤ selectedStabilizer X move (.inl a) :=
  selected_stabilizer_contains_red X move Y
    (selected_component_reaches_red d X move e included geo hyp o iso proper properOrbit largeM N
      spread overlap nonemptyBlack blackConv redSuper cosets coBlack coRed attach a Y py big)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction.selected_component_reaches_red
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction.selected_component_full
