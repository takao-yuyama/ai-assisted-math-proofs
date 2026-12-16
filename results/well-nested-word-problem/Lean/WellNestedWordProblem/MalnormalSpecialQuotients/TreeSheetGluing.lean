import WellNestedWordProblem.MalnormalSpecialQuotients.TreeTorsionFixedVertex
import WellNestedWordProblem.CubicalGeometry.ChamberMonodromy
import WellNestedWordProblem.MalnormalSpecialQuotients.TreeEdgeOrbits

/-! A compatible identification on the two ends of one edge orbit
propagates to an equivariant identification on every translated edge.
Tree paths turn these identifications into a group representation. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open WellNestedWordProblem.CubicalGeometry.SquarePaths SimpleGraph

variable {G A V : Type} [Group G] [Group A] [MulAction G V] {X : SimpleGraph V}

section Transport

variable (act : G → V → A)
variable (product : ∀ g h x, act (g*h) x = act g (h • x)*act h x)

private def transport (t : A) (g : G) (x y : V) : A :=
  act g x*t*(act g y)⁻¹

include product in
private theorem transport_mul (t : A) (g h : G) (x y : V) :
    transport act t (g*h) x y = act g (h • x)*transport act t h x y*(act g (h • y))⁻¹ := by
  simp only [transport,product,mul_inv_rev]
  group

variable {a b : V} (t : A)

include product in
private theorem common_transport
    (rel : ∀ k : G, k • a = a → k • b = b → t*act k b = act k a*t)
    (g h : G) (left : g • a = h • a) (right : g • b = h • b) :
    transport act t g a b = transport act t h a b := by
  let k := h⁻¹*g
  have ka : k • a = a := by simp only [k,mul_smul,left,inv_smul_smul]
  have kb : k • b = b := by simp only [k,mul_smul,right,inv_smul_smul]
  have small : transport act t k a b = t := by
    rw [transport,←rel k ka kb]
    group
  calc
    transport act t g a b = transport act t (h*k) a b := by rw [show h*k = g from mul_inv_cancel_left h g]
    _ = transport act t h a b := by rw [transport_mul act product,ka,kb,small,transport]

private theorem no_mixed_transport (edge : X.Adj a b) (safe : WithoutInversions G X)
    (g h : G) (left : g • a = h • b) (right : g • b = h • a) : False := by
  have swap₁ : (h⁻¹*g) • a = b := by simp only [mul_smul,left,inv_smul_smul]
  have swap₂ : (h⁻¹*g) • b = a := by simp only [mul_smul,right,inv_smul_smul]
  exact safe (h⁻¹*g) edge swap₁ swap₂

private def EdgeTransport (x y : V) (s : A) : Prop :=
  (∃ g : G, g • a = x ∧ g • b = y ∧ s = transport act t g a b) ∨
  (∃ g : G, g • a = y ∧ g • b = x ∧ s = (transport act t g a b)⁻¹)

include product in
private theorem transport_unique (edge : X.Adj a b) (safe : WithoutInversions G X)
    (rel : ∀ k : G, k • a = a → k • b = b → t*act k b = act k a*t)
    {x y : V} {s s' : A} (p : EdgeTransport (a := a) (b := b) act t x y s)
    (q : EdgeTransport (a := a) (b := b) act t x y s') : s = s' := by
  rcases p with ⟨g,gx,gy,rfl⟩ | ⟨g,gy,gx,rfl⟩ <;>
    rcases q with ⟨h,hx,hy,rfl⟩ | ⟨h,hy,hx,rfl⟩
  · exact common_transport act product t rel g h (gx.trans hx.symm) (gy.trans hy.symm)
  · exact (no_mixed_transport edge safe g h (gx.trans hx.symm) (gy.trans hy.symm)).elim
  · exact (no_mixed_transport edge safe g h (gy.trans hy.symm) (gx.trans hx.symm)).elim
  · exact congrArg Inv.inv (common_transport act product t rel g h (gy.trans hy.symm) (gx.trans hx.symm))

include product in
private theorem transport_equivariant (g : G) {x y : V} {s : A}
    (p : EdgeTransport (a := a) (b := b) act t x y s) :
    EdgeTransport (a := a) (b := b) act t (g • x) (g • y) (act g x*s*(act g y)⁻¹) := by
  rcases p with ⟨h,hx,hy,rfl⟩ | ⟨h,hy,hx,rfl⟩
  · refine .inl ⟨g*h,by rw [mul_smul,hx],by rw [mul_smul,hy],?_⟩
    rw [transport_mul act product,hx,hy]
  · refine .inr ⟨g*h,by rw [mul_smul,hy],by rw [mul_smul,hx],?_⟩
    rw [transport_mul act product,hx,hy]
    group

end Transport

theorem sheet_data_of_one_edge_orbit (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (act : G → V → A) (identity : ∀ v, act 1 v = 1)
    (product : ∀ g h x, act (g*h) x = act g (h • x)*act h x)
    (t : A) (compatible : ∀ g : G, g • a = a → g • b = b → t*act g b = act g a*t) :
    ∃ D : ChamberSheets (treeGrading tree a) G A,D.act=act ∧
      ∀ g : G,D.edge (g • a) (g • b)=act g a*t*(act g b)⁻¹ := by
  classical
  let B := treeGrading tree a
  let Relation := EdgeTransport (a := a) (b := b) act t
  have some_value (x y : V) (e : X.Adj x y) : ∃ s, Relation x y s := by
    obtain ⟨g,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := one x y e
    · exact ⟨_,.inl ⟨g,rfl,rfl,rfl⟩⟩
    · exact ⟨_,.inr ⟨g,rfl,rfl,rfl⟩⟩
  let read (x y : V) : A := if e : X.Adj x y then (some_value x y e).choose else 1
  have spec {x y : V} (e : X.Adj x y) : Relation x y (read x y) := by
    rw [show read x y = (some_value x y e).choose by simp only [read,dite_eq_left e]]
    exact (some_value x y e).choose_spec
  have unique {x y : V} {s s' : A} : Relation x y s → Relation x y s' → s = s' :=
    transport_unique act product t edge safe compatible
  have reverse {x y : V} {s : A} (rel : Relation x y s) : Relation y x s⁻¹ := by
    rcases rel with ⟨g,gx,gy,rfl⟩ | ⟨g,gy,gx,rfl⟩
    · exact .inr ⟨g,gx,gy,rfl⟩
    · exact .inl ⟨g,gy,gx,inv_inv _⟩
  have closed : Closed B read := by
    constructor
    · intro x y e
      exact unique (spec e.symm) (reverse (spec e))
    · intro x y z w xy yw xz zw yz xw
      exact (tree_no_square tree xy yw xz zw yz xw).elim
  have natural (g : G) {x y : V} (e : B.edge x y) :
      read (g • x) (g • y)*act g y = act g x*read x y := by
    have same := unique (spec (moves g e)) (transport_equivariant act product t g (spec e))
    rw [same]
    group
  let D : ChamberSheets B G A := ⟨read,closed,act,identity,product,natural⟩
  refine ⟨D,rfl,fun g=>?_⟩
  exact unique (spec (moves g edge)) (.inl ⟨g,rfl,rfl,rfl⟩)

theorem representation_of_one_edge_orbit (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (act : G → V → A) (identity : ∀ v, act 1 v = 1)
    (product : ∀ g h x, act (g*h) x = act g (h • x)*act h x)
    (t : A) (compatible : ∀ g : G, g • a = a → g • b = b → t*act g b = act g a*t) :
    ∃ ρ : G →* A, ∀ g v, g • v = v → (ρ g = 1 ↔ act g v = 1) := by
  obtain ⟨D,acts,_⟩ := sheet_data_of_one_edge_orbit tree moves safe edge one act identity product t compatible
  let B := treeGrading tree a
  have root (x : V) (zero : B.level x = 0) : x = a :=
    ((tree.connected a x).dist_eq_zero_iff.mp zero).symm
  obtain ⟨ρ,readρ⟩ := sheet_representation B a root (fun g _ _ e => moves g e) D
  refine ⟨ρ,fun g v fixed => ?_⟩
  have calcρ := readρ g v
  change ρ g = potential B D.edge (g • v)*D.act g v*(potential B D.edge v)⁻¹ at calcρ
  rw [fixed,acts] at calcρ
  rw [calcρ]
  exact ⟨fun h => by
    apply mul_left_cancel (a := potential B D.edge v)
    exact (mul_inv_eq_one.mp h).trans (mul_one _).symm,
    fun h => by rw [h,mul_one,mul_inv_cancel]⟩

theorem torsionfree_cover_of_one_edge_orbit [Finite A] (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (act : G → V → A) (identity : ∀ v, act 1 v = 1)
    (product : ∀ g h x, act (g*h) x = act g (h • x)*act h x)
    (t : A) (compatible : ∀ g : G, g • a = a → g • b = b → t*act g b = act g a*t)
    (local_detection : ∀ g v, g • v = v → IsOfFinOrder g → act g v = 1 → g = 1) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ g ∈ N, IsOfFinOrder g → g = 1 := by
  obtain ⟨ρ,match_⟩ := representation_of_one_edge_orbit tree moves safe edge one act identity product t compatible
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker,fun g mem tor => ?_⟩
  obtain ⟨v,fixed⟩ := torsion_fixes_tree_vertex tree a moves safe g tor
  exact local_detection g v fixed tor ((match_ g v fixed).mp mem)

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.representation_of_one_edge_orbit
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.torsionfree_cover_of_one_edge_orbit
