import WellNestedWordProblem.CubicalGeometry.ConvexWallCutWindow
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRobustWallCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHorizontalWallParity

/-! Robust physical cuts in a developed Artin collar are measured
against the full wall support. Thus their two endpoints remain
far from either bank after bounded tracking to the ambient arc. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V : Type} {E : L→L→Prop} {X : Local E V} {o : V}

def developedNativeSupport (w : PhysicalWall E) : Set (sites X o) :=
  {x | x.val∈nativeArtinSupport w}

theorem DevelopedEdge.bank_sites_in_native_support [Finite V] {a : L} (d : DevelopedEdge X o a) (plus : Bool) :
    (d.nativeBank plus).sites ⊆ developedNativeSupport d.physicalWall := by
  intro x hx
  rw [d.native_bank_sites] at hx
  obtain ⟨u,labels,endpoint⟩ := developed_edge_at_turn_bank d x plus hx
  rw [←labels,←endpoint]
  cases plus
  · right
    change (QuotientGroup.mk (u.terminal.val*(gen E a)⁻¹) : Index E a)=QuotientGroup.mk u.initial.val
    rw [u.advance,mul_inv_cancel_right]
  · exact Or.inl rfl

theorem far_from_developed_support_after_tracking {w : PhysicalWall E} {x y : sites X o}
    {κ : ℕ} (away : w∉wallNearSite (metric X o) developedNativeSupport (2*κ) x)
    (near : (metric X o).d x y≤κ) :
    y∉Superconvex.neighborhood (metric X o) (developedNativeSupport w) κ := by
  rintro ⟨z,inside,close⟩
  exact away ⟨z,inside,(metric X o).triangle x y z |>.trans (by omega)⟩

theorem native_developed_halfspace_convex (ir : ∀ a,¬E a a) (w : PhysicalWall E) (s : Bool) :
    Convex (metric X o) {x | developedArtinSign w x=s} :=
  fun x hx y hy z bet=>physical_side_convex E w.1 w.2 (ir w.1) s x.val hx y.val hy z.val bet

theorem developed_artin_unique_cut_in_window [Finite V] (ir : ∀ a,¬E a a) (w : PhysicalWall E)
    (p : Arc (metric X o)) {l r : ℕ} (lr : l ≤ r) (valid : r ≤ p.n)
    (separated : developedArtinSign w (p.v l)≠developedArtinSign w (p.v r)) :
    ∃ (k : ℕ) (a : L) (d : DevelopedEdge X o a), l ≤ k ∧ k < r ∧ w=d.physicalWall ∧
      ((d.initial=p.v k ∧ d.terminal=p.v (k+1)) ∨ (d.initial=p.v (k+1) ∧ d.terminal=p.v k)) ∧
      ∀ i < p.n,developedArtinSign w (p.v i)≠developedArtinSign w (p.v (i+1)) → i=k := by
  obtain ⟨k,kl,kr,cross,unique⟩ := convex_sign_unique_cut_in_window (developedArtinSign w)
    (native_developed_halfspace_convex ir w) p lr valid separated
  have step : (metric X o).d (p.v k) (p.v (k+1))=1 := by
    rw [p.iso k (k+1) (by omega) (by omega)]
    omega
  obtain ⟨a,d,points⟩ := developed_metric_unit_is_native_edge step
  have reads : w∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal := by
    rcases points with ⟨l,r⟩|⟨l,r⟩
    · exact l.symm ▸ r.symm ▸ cross
    · exact l.symm ▸ r.symm ▸ cross.symm
  rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)] at reads
  exact ⟨k,a,d,kl,kr,Set.mem_singleton_iff.mp reads,points,unique⟩

variable [Fintype L]

theorem developed_native_supports_locally_finite (x : sites X o) (R : ℕ) :
    (wallNearSite (metric X o) developedNativeSupport R x).Finite :=
  (native_artin_wall_supports_locally_finite x.val R).subset (by
    rintro w ⟨z,hz,near⟩
    exact ⟨z.val,hz,near⟩)

theorem uniformly_many_developed_native_supports (R : ℕ) :
    ∃ B, ∀ x : sites X o,(wallNearSite (metric X o) developedNativeSupport R x).ncard ≤ B := by
  obtain ⟨B,read⟩ := uniformly_many_artin_walls_near_site (E:=E) R
  exact ⟨B,fun x=>(Set.ncard_le_ncard (by
    rintro w ⟨z,hz,near⟩
    exact ⟨z.val,hz,near⟩) (native_artin_wall_supports_locally_finite x.val R)).trans (read x.val)⟩

theorem robust_developed_horizontal_cut_on {I : Type}
    (C : I→Set (sites X o)) (horizontal : I→Set (PhysicalWall E))
    (separates : ∀ B : ℕ,∃ J : ℕ,∀ i,∀ x∈C i,∀ y∈C i,J<(metric X o).d x y →
      B<(horizontal i∩physicalSeparators developedArtinSign x y).ncard) :
    ∀ R,∃ J : ℕ,∀ i,∀ x∈C i,∀ y∈C i,J<(metric X o).d x y →
      ∃ w∈horizontal i,
        w∉wallNearSite (metric X o) developedNativeSupport R x ∧
        w∉wallNearSite (metric X o) developedNativeSupport R y ∧
        ∀ x' y',(metric X o).d x x'≤R → (metric X o).d y y'≤R →
          developedArtinSign w x'≠developedArtinSign w y' :=
  robust_horizontal_cuts_in_family developedArtinSign developedNativeSupport (geodesic X o) horizontal C
    (fun w x y step flip=>artin_unit_change_meets_wall_support w x.val y.val step flip)
    developed_native_supports_locally_finite uniformly_many_developed_native_supports separates

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_artin_unique_cut_in_window
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.robust_developed_horizontal_cut_on
