import WellNestedWordProblem.MalnormalSpecialQuotients.VertexQuotientSheets
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! For a finite edge stabilizer, the compatible finite vertex
quotients can be chosen from the existing special-model covers.
The resulting normal cover has trivial edge stabilizers and
contains no nonidentity torsion. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open WellNestedWordProblem.CubicalGeometry.Depth

variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

private theorem conjugation_of_fixed_cocycle {g : G} {v : V} (fix : g • v = v) :
    (vertexCocycle G g v).val = (MulAut.conj (vertexTransport G v)⁻¹) g := by
  rw [vertex_cocycle_of_fixed fix,MulAut.conj_apply,inv_inv]

private theorem fixed_cocycle_eq_one {g : G} {v : V} (fix : g • v = v) :
    vertexCocycle G g v = 1 ↔ g = 1 := by
  rw [←Subtype.coe_inj,conjugation_of_fixed_cocycle fix]
  exact map_eq_one_iff _ (MulAut.conj (vertexTransport G v)⁻¹).injective

/-- Compatible finite-index normal subgroups of the representative vertex
stabilizers give a torsion-free normal cover whenever the chosen vertex
subgroups are torsion-free. -/
theorem torsionfree_cover_of_compatible_vertex_kernels (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (K : ∀ i : Orbit G V, FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out))
    (torsion : ∀ i g, g∈(K i).toSubgroup → IsOfFinOrder g → g=1)
    (compatible : ∀ g : edgeGroup G a b,
      vertexCocycle G g.val a ∈ (K (vertexClass G a)).toSubgroup ↔
        vertexCocycle G g.val b ∈ (K (vertexClass G b)).toSubgroup) :
    ∃ N : FiniteIndexNormalSubgroup G,
      (∀ g∈N, IsOfFinOrder g → g=1) ∧
      ∀ g v, g • v=v → (g∈N ↔ vertexCocycle G g v∈(K (vertexClass G v)).toSubgroup) := by
  obtain ⟨N,exact_⟩ := finite_normal_exact_vertex_kernels tree moves safe edge one K compatible
  refine ⟨N,?_,exact_⟩
  intro g inside finite_order
  obtain ⟨v,fix⟩ := torsion_fixes_tree_vertex tree a moves safe g finite_order
  let k := vertexCocycle G g v
  have ck := conjugation_of_fixed_cocycle fix
  obtain ⟨n,pos,power⟩ := finite_order.exists_pow_eq_one
  have after : IsOfFinOrder k := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext ?_⟩
    change k.val^n = 1
    rw [ck,←map_pow,power,map_one]
  exact (fixed_cocycle_eq_one fix).mp (torsion _ k ((exact_ g v fix).mp inside) after)

theorem finite_edge_torsionfree_cover (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (models : ∀ v : V, VirtualFiniteSpecialModel (MulAction.stabilizer G v))
    [Finite (edgeGroup G a b)] :
    ∃ N : FiniteIndexNormalSubgroup G, (∀ g ∈ N, IsOfFinOrder g → g = 1) ∧
      ∀ g : edgeGroup G a b, g.val ∈ N → g = 1 := by
  classical
  let target : Set G := (Set.range (fun g : edgeGroup G a b => (vertexCocycle G g.val a).val)) ∪
    (Set.range (fun g : edgeGroup G a b => (vertexCocycle G g.val b).val))
  have finite : target.Finite := Set.Finite.union (Set.finite_range _) (Set.finite_range _)
  let candidates (i : Orbit G V) : Set (MulAction.stabilizer G i.out) :=
    (fun h => h.val) ⁻¹' target
  have finite' (i : Orbit G V) : (candidates i).Finite := finite.preimage Subtype.val_injective.injOn
  let bad (i : Orbit G V) := (finite' i).toFinset.erase 1
  have chosen (i : Orbit G V) :
      ∃ K : FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out),
        (∀ x ∈ bad i, x ∉ K) ∧ ∀ x ∈ K, IsOfFinOrder x → x = 1 :=
    model_covers (models i.out) (bad i) (Finset.notMem_erase _ _)
  choose K excluded torsion using chosen
  have kernel_trivial (g : edgeGroup G a b) (v : V) (fix : g.val • v = v)
      (hit : (vertexCocycle G g.val v).val ∈ target) :
      vertexCocycle G g.val v ∈ (K (vertexClass G v)).toSubgroup ↔ g.val = 1 := by
    constructor
    · intro member
      by_contra no
      have nontrivial : vertexCocycle G g.val v ≠ 1 := fun h => no ((fixed_cocycle_eq_one fix).mp h)
      have in_bad : vertexCocycle G g.val v ∈ bad (vertexClass G v) :=
        Finset.mem_erase.mpr ⟨nontrivial,(finite' _).mem_toFinset.mpr hit⟩
      exact excluded _ _ in_bad member
    · intro eq
      rw [(fixed_cocycle_eq_one fix).mpr eq]
      exact (K (vertexClass G v)).toSubgroup.one_mem
  have left (g : edgeGroup G a b) :=
    kernel_trivial g a g.property.1 (Or.inl ⟨g,rfl⟩)
  have right (g : edgeGroup G a b) :=
    kernel_trivial g b g.property.2 (Or.inr ⟨g,rfl⟩)
  obtain ⟨N,nt,exact_⟩ := torsionfree_cover_of_compatible_vertex_kernels tree moves safe edge one K
    torsion (fun g => (left g).trans (right g).symm)
  exact ⟨N,nt,fun g inside => Subtype.ext ((left g).mp ((exact_ g.val a g.property.1).mp inside))⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_edge_torsionfree_cover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.torsionfree_cover_of_compatible_vertex_kernels
