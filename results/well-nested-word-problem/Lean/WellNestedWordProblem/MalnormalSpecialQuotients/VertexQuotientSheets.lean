import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates
import WellNestedWordProblem.MalnormalSpecialQuotients.RegularSheetActions
import WellNestedWordProblem.MalnormalSpecialQuotients.TreeSheetGluing
import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity

/-! Regular sheets for compatible finite vertex quotients. Matching
the two induced kernels on an edge is sufficient to match the
permutations along that edge, even when the vertex indices differ. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
open scoped BigOperators

noncomputable section

theorem common_degree_regular_actions {I : Type} [Fintype I]
    {H : I → Type} [∀ i, Group (H i)] (K : ∀ i, FiniteIndexNormalSubgroup (H i)) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : ∀ i, H i →* Equiv.Perm (Fin d),
      ∀ i g x, f i g x = x ↔ g ∈ (K i).toSubgroup := by
  classical
  let _ (i : I) := (K i).isNormal'
  let _ (i : I) := (K i).isFiniteIndex'
  let Q (i : I) := H i ⧸ (K i).toSubgroup
  let size (i : I) := Nat.card (Q i)
  let d := ∏ i : I, size i
  let n (i : I) := ∏ j ∈ Finset.univ.erase i, size j
  let pack (i : I) := Q i × Fin (n i)
  have positive (i : I) : 0 < size i := Nat.card_pos
  have balance (i : I) : Nat.card (pack i) = Nat.card (Fin d) := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]
    change size i*n i = d
    rw [mul_comm]
    exact Finset.prod_erase_mul Finset.univ size (Finset.mem_univ i)
  let chart (i : I) := (Finite.card_eq.mp (balance i)).some
  let _ (i : I) : MulAction (Q i) (pack i) := {
    smul := fun g x => (g*x.1,x.2)
    one_smul := fun x => Prod.ext (one_mul _) rfl
    mul_smul := fun g h x => Prod.ext (mul_assoc _ _ _) rfl }
  let r (i : I) := MulAction.toPermHom (Q i) (pack i)
  let π (i : I) := QuotientGroup.mk' (K i).toSubgroup
  let f (i : I) : H i →* Equiv.Perm (Fin d) :=
    (chart i).permCongrHom.toMonoidHom.comp ((r i).comp (π i))
  refine ⟨d,Finset.prod_pos (fun i _ => positive i),f,?_⟩
  intro i g x
  obtain ⟨⟨q,n₀⟩,rfl⟩ := (chart i).surjective x
  have read : f i g (chart i (q,n₀)) = chart i (π i g*q,n₀) := by
    change chart i (r i (π i g) ((chart i).symm (chart i (q,n₀)))) = _
    rw [(chart i).symm_apply_apply]
    rfl
  rw [read,(chart i).injective.eq_iff]
  exact ⟨fun h => (QuotientGroup.eq_one_iff g).mp
    (mul_right_cancel (congrArg Prod.fst h |>.trans (one_mul q).symm)),
    fun h => by rw [show π i g = 1 from (QuotientGroup.eq_one_iff g).mpr h,one_mul]⟩

variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

theorem vertex_orbits_finite_of_one_edge_orbit (tree : X.IsTree) {a b : V} (edge : X.Adj a b)
    (one : ∀ x y, X.Adj x y → Cross G a b x y) : Finite (Orbit G V) := by
  classical
  let f (q : Bool) := if q then vertexClass G a else vertexClass G b
  apply Finite.of_surjective f
  intro q
  induction q using Quotient.inductionOn with
  | _ v =>
    change ∃ x, f x = vertexClass G v
    have at_vertex : ∃ w, X.Adj v w := by
      by_cases eq : v = a
      · exact ⟨b,eq.symm ▸ edge⟩
      obtain ⟨p⟩ := tree.connected v a
      cases p with
      | nil => exact (eq rfl).elim
      | cons e _ => exact ⟨_,e⟩
    obtain ⟨w,e⟩ := at_vertex
    obtain ⟨g,⟨rfl,_⟩ | ⟨_,rfl⟩⟩ := one v w e
    · exact ⟨true,(vertex_class_smul G g a).symm⟩
    · exact ⟨false,(vertex_class_smul G g b).symm⟩

variable {A : Type} [Group A]

private def fixedRepresentation (f : ∀ i : Orbit G V, MulAction.stabilizer G i.out →* A) (v : V) :
    MulAction.stabilizer G v →* A where
  toFun g := vertexSheetAction f g.val v
  map_one' := vertex_sheet_action_one f v
  map_mul' g h := by
    have fix : h.val • v = v := h.property
    change vertexSheetAction f (g.val*h.val) v = vertexSheetAction f g.val v*vertexSheetAction f h.val v
    rw [vertex_sheet_action_mul,fix]

/-- Coherent finite quotients of the vertex stabilizers give a finite
quotient of the acting group inducing exactly the chosen kernels. -/
theorem finite_normal_exact_vertex_kernels (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (K : ∀ i : Orbit G V, FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out))
    (compatible : ∀ g : edgeGroup G a b,
      vertexCocycle G g.val a ∈ (K (vertexClass G a)).toSubgroup ↔
        vertexCocycle G g.val b ∈ (K (vertexClass G b)).toSubgroup) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ g v, g • v = v →
      (g ∈ N ↔ vertexCocycle G g v ∈ (K (vertexClass G v)).toSubgroup) := by
  classical
  let _ := vertex_orbits_finite_of_one_edge_orbit tree edge one
  let _ : Fintype (Orbit G V) := Fintype.ofFinite _
  obtain ⟨d,positive,f,local_⟩ := common_degree_regular_actions K
  let l := (fixedRepresentation f a).comp (Subgroup.inclusion (inf_le_left :
    edgeGroup G a b ≤ MulAction.stabilizer G a))
  let r := (fixedRepresentation f b).comp (Subgroup.inclusion (inf_le_right :
    edgeGroup G a b ≤ MulAction.stabilizer G b))
  have local_kernel (g : G) (v : V) :
      vertexSheetAction f g v = 1 ↔ vertexCocycle G g v ∈ (K (vertexClass G v)).toSubgroup := by
    constructor
    · intro eq
      let o : Fin d := ⟨0,positive⟩
      exact (local_ _ _ o).mp (congrArg (fun ρ : Equiv.Perm (Fin d) => ρ o) eq)
    · intro mem
      apply Equiv.ext
      intro x
      exact (local_ _ _ x).mpr mem
  have same : r.ker = l.ker := by
    ext g
    change vertexSheetAction f g.val b = 1 ↔ vertexSheetAction f g.val a = 1
    rw [local_kernel,local_kernel,compatible g]
  obtain ⟨t,intertwine⟩ := regular_actions_intertwine r l same
    (fun g x h => (local_kernel g.val b).mpr ((local_ _ _ x).mp h))
    (fun g x h => (local_kernel g.val a).mpr ((local_ _ _ x).mp h)) rfl
  have across (g : G) (a_fix : g • a = a) (b_fix : g • b = b) :
      t*vertexSheetAction f g b = vertexSheetAction f g a*t := by
    apply Equiv.ext
    intro x
    exact intertwine ⟨g,a_fix,b_fix⟩ x
  obtain ⟨ρ,seen⟩ := representation_of_one_edge_orbit tree moves safe edge one
    (vertexSheetAction f) (vertex_sheet_action_one f) (vertex_sheet_action_mul f) t across
  exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker,
    fun g v fix => (seen g v fix).trans (local_kernel g v)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.vertex_orbits_finite_of_one_edge_orbit
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_normal_exact_vertex_kernels
