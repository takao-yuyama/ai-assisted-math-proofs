import WellNestedWordProblem.FiniteCyclicHierarchy.TreeSides
import Mathlib.Algebra.Group.Action.End

/-! Equivariance of the directions toward points and toward the images
under a fixed-point-free automorphism. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

open SimpleGraph
variable {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}

def mapDart (f : X ≃g Y) (e : X.Dart) : Y.Dart :=
  ⟨(f e.fst, f e.snd), f.map_adj_iff.mpr e.adj⟩

private def mapComplement (f : X ≃g Y) (e : X.Dart) :
    X.deleteEdges {e.edge} →g Y.deleteEdges {(mapDart f e).edge} where
  toFun := f
  map_rel' := by
    intro x y adj
    obtain ⟨edge, avoids⟩ := deleteEdges_adj.mp adj
    apply deleteEdges_adj.mpr
    refine ⟨f.map_adj_iff.mpr edge, ?_⟩
    intro same
    apply avoids
    rw [Set.mem_singleton_iff] at same ⊢
    rcases Sym2.eq_iff.mp same with ⟨first, second⟩ | ⟨first, second⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨f.injective first, f.injective second⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨f.injective first, f.injective second⟩)

theorem shore_map (f : X ≃g Y) (e : X.Dart) (x : V) :
    shore (mapDart f e) (f x) ↔ shore e x := by
  have inverse : mapDart f.symm (mapDart f e) = e := by
    ext <;> exact f.symm_apply_apply _
  exact ⟨fun h => by
    have back : shore (mapDart f.symm (mapDart f e)) (f.symm (f x)) :=
      h.map (mapComplement f.symm (mapDart f e))
    rwa [inverse, f.symm_apply_apply] at back,
    fun h => h.map (mapComplement f e)⟩

def moved (f : X ≃g Y) (A : TreeOrientation X) : TreeOrientation Y where
  forward x y := A.forward (f.symm x) (f.symm y)
  adjacent {_ _} h := f.symm.map_adj_iff.mp (A.adjacent h)
  single {_ _ _} h k := f.symm.injective (A.single h k)
  opposite {_ _} adj := A.opposite (f.symm.map_adj_iff.mpr adj)

theorem moved_forward (f : X ≃g Y) (A : TreeOrientation X) {x y : V} :
    (moved f A).forward (f x) (f y) ↔ A.forward x y := by
  change A.forward (f.symm (f x)) (f.symm (f y)) ↔ A.forward x y
  simp only [f.symm_apply_apply]

theorem point_forward_map (f : X ≃g Y) (tx : X.IsTree) (ty : Y.IsTree) (p : V) {x y : V} :
    (point ty (f p)).forward (f x) (f y) ↔ (point tx p).forward x y := by
  constructor
  · rintro ⟨adj, side⟩
    let e : X.Dart := ⟨(x, y), f.map_adj_iff.mp adj⟩
    exact ⟨e.adj, (shore_map f e.symm p).mp side⟩
  · rintro ⟨adj, side⟩
    let e : X.Dart := ⟨(x, y), adj⟩
    exact ⟨f.map_adj_iff.mpr adj, (shore_map f e.symm p).mpr side⟩

section Action

variable {G : Type} [Group G] [MulAction G V]
variable (preserves : ∀ (g : G) ⦃x y : V⦄, X.Adj x y → X.Adj (g • x) (g • y))

def graphIso (g : G) : X ≃g X where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    change X.Adj (g • x) (g • y) ↔ X.Adj x y
    exact ⟨fun adj => by simpa only [inv_smul_smul] using preserves g⁻¹ adj,
      fun adj => preserves g adj⟩

@[instance_reducible] def mulAction : MulAction G (TreeOrientation X) where
  smul g A := moved (graphIso preserves g) A
  one_smul A := by
    apply TreeOrientation.ext
    funext x y
    change A.forward ((1 : G)⁻¹ • x) ((1 : G)⁻¹ • y) = A.forward x y
    rw [inv_one, one_smul, one_smul]
  mul_smul g h A := by
    apply TreeOrientation.ext
    funext x y
    change A.forward ((g * h)⁻¹ • x) ((g * h)⁻¹ • y) =
      A.forward (h⁻¹ • (g⁻¹ • x)) (h⁻¹ • (g⁻¹ • y))
    rw [mul_inv_rev, mul_smul, mul_smul]

theorem smul_forward_iff (g : G) (A : TreeOrientation X) (x y : V) :
    let _ := mulAction preserves
    (g • A).forward (g • x) (g • y) ↔ A.forward x y :=
  moved_forward (graphIso preserves g) A

theorem smul_point (tree : X.IsTree) (g : G) (x : V) :
    let _ := mulAction preserves
    g • point tree x = point tree (g • x) := by
  let _ := mulAction preserves
  apply TreeOrientation.ext
  funext u v
  apply propext
  have law := point_forward_map (graphIso preserves g) tree tree x (x := g⁻¹ • u) (y := g⁻¹ • v)
  change (point tree (g • x)).forward (g • (g⁻¹ • u)) (g • (g⁻¹ • v)) ↔
    (point tree x).forward (g⁻¹ • u) (g⁻¹ • v) at law
  change (point tree x).forward (g⁻¹ • u) (g⁻¹ • v) ↔ (point tree (g • x)).forward u v
  exact (by simpa only [smul_inv_smul] using law.symm)

theorem smul_toward_image (tree : X.IsTree) (g : G) (fixed : ∀ x : V, g • x ≠ x)
    (no : ∀ x y, X.Adj x y → g • x = y → g • y ≠ x) :
    let _ := mulAction preserves
    let A := towardImage tree (graphIso preserves g).toHom fixed no
    g • A = A := by
  let _ := mulAction preserves
  dsimp only
  apply TreeOrientation.ext
  funext u v
  apply propext
  have law := point_forward_map (graphIso preserves g) tree tree (g • (g⁻¹ • u))
    (x := g⁻¹ • u) (y := g⁻¹ • v)
  change (point tree (g • (g • (g⁻¹ • u)))).forward (g • (g⁻¹ • u)) (g • (g⁻¹ • v)) ↔
    (point tree (g • (g⁻¹ • u))).forward (g⁻¹ • u) (g⁻¹ • v) at law
  change (point tree (g • (g⁻¹ • u))).forward (g⁻¹ • u) (g⁻¹ • v) ↔
    (point tree (g • u)).forward u v
  exact (by simpa only [smul_inv_smul] using law.symm)

end Action
end WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation.smul_toward_image
