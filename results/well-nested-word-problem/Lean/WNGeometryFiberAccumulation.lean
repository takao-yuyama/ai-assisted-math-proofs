import WNGeometryFiberRayTracking
import Mathlib.Topology.Sequences

/-! Failure of finite generation forces distinct translates of a fibre
to accumulate at two distinct ordinary boundary points within one fibre. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Filter Topology WellNestedWordProblem.Geometry.SequenceBoundary
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)

section Separation

theorem close_swap (a b : Y) (L : ℕ) (h : Close a b L) : Close b a L := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun i j hi hj => ?_⟩
  have near := h j i hj hi
  unfold Deep at near ⊢
  rw [(wordDistance m).symm]
  omega

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]
variable (α : G →* Z ≃ₜ Z) (q : Boundary (wordDistance m) (1 : G) → Z)

include hyp in
theorem separated_fibers_accumulate (continuous : Continuous q)
    {z : Z} {L : ℕ} (large : (separatedFiberOrbit m α q z L).Infinite) :
    ∃ (a b : Y) (u v : ℕ → Y), a ≠ b ∧ q a = q b ∧ Function.Injective (q ∘ u) ∧
      (∀ n, q (u n) = q (v n) ∧ q (u n) ∈ range (fun g : G => α g z) ∧ ¬ Close (u n) (v n) L) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  classical
  let _ : CompactSpace Y := compact_boundary m C hyp
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let _ : SecondCountableTopology Y := second_countable_boundary m C hyp
  let S := separatedFiberOrbit m α q z L
  let e := Set.Infinite.natEmbedding S large
  have choose_pair (n : ℕ) : ∃ x y, q x = (e n).val ∧ q y = (e n).val ∧ ¬ Close x y L :=
    (e n).property.2
  choose p r p_eq r_eq apart using choose_pair
  let pair (n : ℕ) : Y × Y := (p n,r n)
  obtain ⟨⟨a,b⟩, φ, increase, limits⟩ := CompactSpace.tendsto_subseq pair
  let u := p ∘ φ
  let v := r ∘ φ
  have towardA : Tendsto u atTop (𝓝 a) := (continuous_fst.tendsto (a,b)).comp limits
  have towardB : Tendsto v atTop (𝓝 b) := (continuous_snd.tendsto (a,b)).comp limits
  have distinct : a ≠ b := by
    rintro rfl
    have lu : ∀ᶠ n in atTop, Close a (u n) (L+C) := towardA (cone_nhds C hyp a (L+C))
    have lv : ∀ᶠ n in atTop, Close a (v n) (L+C) := towardB (cone_nhds C hyp a (L+C))
    obtain ⟨i, cu, cv⟩ := (lu.and lv).exists
    exact apart (φ i) (both_comp C hyp 1 L (close_swap m a (u i) (L+C) cu) cv)
  have matching (i : ℕ) : q (u i) = q (v i) := (p_eq (φ i)).trans (r_eq (φ i)).symm
  have limit_same : q a = q b :=
    tendsto_nhds_unique_of_forall ((continuous.tendsto a).comp towardA)
      ((continuous.tendsto b).comp towardB) matching
  refine ⟨a,b,u,v,distinct,limit_same,?_,fun n => ?_,towardA,towardB⟩
  · intro i j equal
    have same : (e (φ i)).val = (e (φ j)).val :=
      (p_eq (φ i)).symm.trans (equal.trans (p_eq (φ j)))
    exact increase.injective (e.injective (Subtype.ext same))
  · exact ⟨matching n, (p_eq (φ n)).symm ▸ (e (φ n)).property.1, apart (φ n)⟩

variable (equivariant : ∀ g x, q (boundaryAction m C hyp g x) = α g (q x))

include equivariant in
theorem non_finitely_generated_fiber_orbit_accumulates (continuous : Continuous q)
    {z : Z} (large : (q ⁻¹' {z}).Nontrivial) (not_fg : ¬ (fiberStabilizer α z).FG) :
    ∃ (L : ℕ) (a b : Y) (u v : ℕ → Y), a ≠ b ∧ q a = q b ∧ Function.Injective (q ∘ u) ∧
      (∀ n, q (u n) = q (v n) ∧ q (u n) ∈ range (fun g : G => α g z) ∧ ¬ Close (u n) (v n) L) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) := by
  obtain ⟨L, enough⟩ := exists_depth_fiber_fg_of_finite_separated_orbit m C hyp α q equivariant large
  exact ⟨L, separated_fibers_accumulate m C hyp α q continuous (fun h => not_fg (enough h))⟩

#print axioms close_swap
#print axioms separated_fibers_accumulate
#print axioms non_finitely_generated_fiber_orbit_accumulates

end Separation

end WellNestedWordProblem.Geometry.RayBoundary
