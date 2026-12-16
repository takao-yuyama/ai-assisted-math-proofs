import WellNestedWordProblem.RelativeSurfaceMaps.FinitePhysicalCylinders

namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
open WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] WNPlane.projectInstance

variable {G V T : Type} [Group G] {t : Rooted V} {a : Action G V t} {ev : T → G}
variable (live : LiveEdges a)
local notation "D" => Cylinders.tree t (direction live)

private theorem further_neighbor (x y : V) (ne : x ≠ y) (branch : ¬ Pruning.Terminal t x) :
    ∃ w, t.Adj x w ∧ (graph t).dist y x + 1 = (graph t).dist y w := by
  obtain ⟨u, close, down⟩ := WNPlane.TreeAction.down (is_tree t) y x ne
  have exists_ : ∃ w, t.Adj x w ∧ w ≠ u := by
    by_contra! h
    exact branch (fun p q hp hq => (h p hp).trans (h q hq).symm)
  obtain ⟨w, ed, diff⟩ := exists_
  refine ⟨w, ed, ?_⟩
  rcases (is_tree t).dist_eq_dist_add_one_of_adj y ed with up | away
  · exact (diff (WNPlane.TreeAction.down_unique (is_tree t) y x w u ed close up.symm down)).elim
  · exact away.symm

private theorem live_touch (x w : V) (edge : t.Adj x w) (c : Center t (direction live))
    (hits : Touches t (direction live) x c) (outside : ¬ Touches t (direction live) w c) :
    ¬ Pruning.Terminal D (.inl x) := by
  obtain ⟨e, en⟩ := endpoints t edge
  let c' := cylinder t (direction live) e
  have touch : atPoint t e x ∧ atPoint t e w := by
    rcases en with ⟨l, r⟩ | ⟨l, r⟩
    · exact ⟨Or.inl l.symm, Or.inr r.symm⟩
    · exact ⟨Or.inr r.symm, Or.inl l.symm⟩
  have other : Touches t (direction live) x c' := ⟨e, rfl, touch.1⟩
  have distinct : c ≠ c' := by
    intro eq
    exact outside ⟨e, eq.symm, touch.2⟩
  exact fun leaf => distinct (Sum.inr.inj (leaf (.inr c) (.inr c')
    ((mixed t (direction live) ..).mpr hits) ((mixed t (direction live) ..).mpr other)))

variable (cyclic : CyclicEdges a) (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1})

include cyclic m wp in
/-- A finite cylinder in a leafless tree has two distinct endpoints
of a diameter, each touching a different cylinder as well. Consequently
both endpoints survive removal of the old terminal vertices. -/
theorem two_persistent_tips (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (fin : FiniteEdgeOrbits a) (leafless : ∀ v, ¬ Pruning.Terminal t v)
    (c : Center t (direction live)) :
    ∃ x y : V, x ≠ y ∧ Touches t (direction live) x c ∧ Touches t (direction live) y c ∧
      ¬ Pruning.Terminal D (.inl x) ∧ ¬ Pruning.Terminal D (.inl y) := by
  classical
  let vertices := cylinder_vertices_finite live cyclic m wp tf fin c
  let U := vertices.toFinset
  have named (v : V) : v ∈ U ↔ Touches t (direction live) v c := vertices.mem_toFinset
  obtain ⟨e, own⟩ := c.property
  have eq : cylinder t (direction live) e = c := Subtype.ext own
  let v := e.val
  let w := t.parent e.val
  have hitV : v ∈ U := (named v).mpr ⟨e, eq, Or.inl rfl⟩
  have hitW : w ∈ U := (named w).mpr ⟨e, eq, Or.inr rfl⟩
  have live_ : (U ×ˢ U).Nonempty := ⟨(v,w), Finset.mem_product.mpr ⟨hitV, hitW⟩⟩
  obtain ⟨⟨x,y⟩, mem, max_⟩ := (U ×ˢ U).exists_max_image (fun p => (graph t).dist p.1 p.2) live_
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp mem
  have same : t.Adj v w := Or.inl ⟨e.property, rfl⟩
  have pos : 0 < (graph t).dist v w := by
    exact Nat.pos_of_ne_zero (fun zero => (show (graph t).Adj v w from same).ne
      (((is_tree t).connected v w).dist_eq_zero_iff.mp zero))
  have largest (p q : V) (hp : p ∈ U) (hq : q ∈ U) :
      (graph t).dist p q ≤ (graph t).dist x y := max_ (p,q) (Finset.mem_product.mpr ⟨hp,hq⟩)
  have ne : x ≠ y := by
    intro h
    have l := largest v w hitV hitW
    rw [h, SimpleGraph.dist_self] at l
    omega
  refine ⟨x, y, ne, (named x).mp hx, (named y).mp hy, ?_, ?_⟩
  · obtain ⟨p, ep, further⟩ := further_neighbor x y ne (leafless x)
    apply live_touch live x p ep c ((named x).mp hx)
    intro inside
    have l := largest y p hy ((named p).mpr inside)
    rw [←further, (graph t).dist_comm (u := y) (v := x)] at l
    omega
  · obtain ⟨q, eq_, further⟩ := further_neighbor y x ne.symm (leafless y)
    apply live_touch live y q eq_ c ((named y).mp hy)
    intro inside
    have l := largest x q hx ((named q).mpr inside)
    rw [←further] at l
    omega

#print axioms two_persistent_tips
end WellNestedWordProblem.BassSerre.Cylinders
