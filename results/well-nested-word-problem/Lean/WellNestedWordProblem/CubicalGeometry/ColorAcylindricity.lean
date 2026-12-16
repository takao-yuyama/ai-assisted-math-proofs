import WellNestedWordProblem.CubicalGeometry.WallColorCorridors
import WNQuasiconvexHeight
import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds

/-! An unbounded joint stabilizer forces two convex boundary
carriers close together. In a developed gallery, agreement
of descending colours excludes such a pair of boundary
components in the same gluing colour. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise

variable {V G W : Type} {D : Distance V} [Group G] [MulAction G V]

theorem close_convex_carriers_of_unbounded_joint_stabilizer
    (δ : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (moves : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    {P Q : Set V} (convexP : Convex D P) (convexQ : Convex D Q)
    {x y : V} (atX : x∈P) (atY : y∈Q)
    (unbounded : ∀ R : ℕ,∃ g : G,g • P=P ∧ g • Q=Q ∧ R<D.d x (g • x)) :
    ∃ a∈P,∃ b∈Q,D.d a b≤4*δ := by
  let L := D.d x y
  let k := L+4*δ+1
  obtain ⟨g,hP,hQ,far⟩ := unbounded (2*k)
  obtain ⟨p,p₀,p₁,len⟩ := geo x (g • x)
  obtain ⟨q,q₀,q₁,_⟩ := geo y (g • y)
  have hi : k≤p.n := by omega
  obtain ⟨j,hj,near⟩ := quadrilateral_middle geo δ hyp p q L k
    (by rw [p₀,q₀]) (by rw [p₁,q₁,moves]) hi
    (by dsimp [k]; omega) (by dsimp [k] at *; omega)
  have xEnd : p.last∈P := p₁.symm ▸ hP ▸ Set.smul_mem_smul_set atX
  have yEnd : q.last∈Q := q₁.symm ▸ hQ ▸ Set.smul_mem_smul_set atY
  have onP : p.v k∈P := by
    apply convexP _ (p₀.symm ▸ atX) _ xEnd
    rw [p.from_first k hi,p.to_last k hi,p.endpoints]
    omega
  have onQ : q.v j∈Q := by
    apply convexQ _ (q₀.symm ▸ atY) _ yEnd
    rw [q.from_first j hj,q.to_last j hj,q.endpoints]
    omega
  exact ⟨p.v k,onP,q.v j,onQ,near⟩

theorem colored_boundary_stabilizer_intersection_finite
    (δ : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (moves : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x R, {g : G | D.d x (g • x)≤R}.Finite)
    (support : W→Set V) (N : W→Finset W) {p : ℕ} (k : ℕ)
    (u v : W) {x y : V} (atX : x∈support u) (atY : y∈support v)
    (convexP : Convex D (support u)) (convexQ : Convex D (support v))
    (nearby : ∀ a∈support u,∀ b∈support v,D.d a b≤4*δ → v∈N u)
    (gallery : ∀ a∈support u,∀ b∈support v,D.d a b≤4*δ →
      ∃ (n : ℕ) (paint : ℕ→W→Fin p) (wall : ℕ→W) (j : Fin p),
        (∀ x y,y∈N x → paint 0 x≠paint 0 y) ∧
        (∀ i<n,v∈N (wall i)) ∧
        (∀ i<n,j<paint i (wall i)) ∧
        (∀ i<n,Same N (k+1) (paint i) (paint (i+1)) (wall i)) ∧
        paint 0 u=j ∧ paint n v=j) :
    Finite (MulAction.stabilizer G (support u)⊓MulAction.stabilizer G (support v) : Subgroup G) := by
  classical
  let H : Subgroup G := MulAction.stabilizer G (support u)⊓MulAction.stabilizer G (support v)
  by_contra no
  have unbounded (R : ℕ) : ∃ g : G,g • support u=support u ∧ g • support v=support v ∧ R<D.d x (g • x) := by
    by_contra! small
    have bounded : (H : Set G)⊆{g : G | D.d x (g • x)≤R} := by
      intro g hg
      exact small g hg.1 hg.2
    exact no ((proper x R).subset bounded).to_subtype
  obtain ⟨a,ha,b,hb,near⟩ := close_convex_carriers_of_unbounded_joint_stabilizer δ hyp geo moves
    convexP convexQ atX atY unbounded
  obtain ⟨n,paint,wall,j,legal,side,high,match_,left,right⟩ := gallery a ha b hb near
  exact corridor N k n paint wall u v j legal (nearby a ha b hb near) side high match_ left right

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.colored_boundary_stabilizer_intersection_finite
