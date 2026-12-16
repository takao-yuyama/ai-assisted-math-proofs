import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalHalfspaces
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallColors

/-! Physical walls meeting two convex carriers cut the gate
projection. Uniform coarse intersection bounds therefore give a
uniform finite bound on the common physical wall family. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {o : V}

abbrev PhysicalWall (E : L → L → Prop) := Σ a : L, Index E a

def wallCuts (w : PhysicalWall E) (S : Set (sites X o)) : Prop :=
  ∀ s : Bool, ∃ v ∈ S, physicalSide E w.1 w.2 v.val = s

theorem shared_wall_cuts_projection {A B : Set (sites X o)} (w : PhysicalWall E) (ir : ¬E w.1 w.1)
    (gate : Gated (metric X o) A) (cutsA : wallCuts w A) (cutsB : wallCuts w B) :
    wallCuts w (projection (metric X o) A B) := by
  intro s
  let S : Set (sites X o) := {v | physicalSide E w.1 w.2 v.val = s}
  have convex : Convex (metric X o) S := by
    intro x hx z hz m between
    exact physical_side_convex E w.1 w.2 ir s x.val hx z.val hz m.val between
  obtain ⟨a,ha,signA⟩ := cutsA s
  obtain ⟨b,hb,signB⟩ := cutsB s
  obtain ⟨p,prox⟩ := gate b
  exact ⟨p,⟨b,hb,prox⟩,gate_preserves_convex_side convex prox ha signB signA⟩

private theorem physical_origin_at_distance_at_most_one (a : L) (g : Artin E) (s : Bool) :
    dist E g (origin E a g s) ≤ 1 := by
  cases s with
  | true =>
    change (wordMetric E).d g g ≤ 1
    rw [(wordMetric E).refl]
    omega
  | false =>
    change size E (g⁻¹*(g*(gen E a)⁻¹)) ≤ 1
    rw [inv_mul_cancel_left,size_inv]
    exact size_le E [(a,true)]

theorem uniformly_finite_shared_physical_walls [Fintype L] [Finite V]
    (X : Local E V) (o : V) (ir : ∀ a, ¬E a a)
    (A B : Set (sites X o)) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (convexA : Convex (metric X o) A) (convexB : Convex (metric X o) B)
    (C M : ℕ) (hyper : Rips.FourPoint (metric X o) C) (overlap : OverlapBound (metric X o) A B C M) :
    ∃ F : Finset (PhysicalWall E),
      F.card ≤ Fintype.card L*((finite_ball E (2*max C M+1)).toFinset.card) ∧
      ∀ w, wallCuts w A → wallCuts w B → w ∈ F := by
  classical
  let D := metric X o
  let R := max C M
  let U := projection D A B
  have gateA := convex_sites_gated X o A nonA convexA
  have gateB := convex_sites_gated X o B nonB convexB
  have diam := bounded_projection C M hyper overlap nonA nonB gateA gateB
  obtain ⟨b,hb⟩ := nonB
  obtain ⟨p,hp⟩ := gateA b
  have root : p ∈ U := ⟨b,hb,hp⟩
  let pool := (Finset.univ : Finset L) ×ˢ (finite_ball E (2*R+1)).toFinset
  let label (z : L × Artin E) : PhysicalWall E := ⟨z.1,QuotientGroup.mk (p.val*z.2)⟩
  refine ⟨pool.image label,?_,?_⟩
  · apply (Finset.card_image_le (f := label)).trans
    have eq : pool.card = Fintype.card L*((finite_ball E (2*R+1)).toFinset.card) := by
      simpa only [pool,Finset.card_univ] using
        (Finset.card_product (Finset.univ : Finset L) (finite_ball E (2*R+1)).toFinset)
    exact eq.le
  · rintro ⟨a,q⟩ cutsA cutsB
    have cuts := shared_wall_cuts_projection (X := X) (o := o) ⟨a,q⟩ (ir a) gateA cutsA cutsB
    obtain ⟨x,hx,sideX⟩ := cuts false
    obtain ⟨y,hy,sideY⟩ := cuts true
    obtain ⟨w,read,short,len⟩ := geodesic_word E x.val y.val
    have finish : x.val*eval E w = y.val := by rw [read,mul_inv_cancel_left]
    have apart : physicalSide E a q x.val ≠ physicalSide E a q (x.val*eval E w) := by
      rw [finish]
      change physicalSide E a q x.val = false at sideX
      change physicalSide E a q y.val = true at sideY
      rw [sideX,sideY]
      decide
    obtain ⟨s,t,u,at_,where_⟩ := physical_separator_occurs_on_minimal E a q (ir a) short apart
    let g := x.val*eval E s
    let h := origin E a g t
    have lenS : s.length ≤ w.length := by rw [at_,List.length_append]; omega
    have near₁ : dist E p.val x.val ≤ R := diam _ root _ hx
    have near₂ : dist E x.val g ≤ R := by
      change size E (x.val⁻¹*(x.val*eval E s)) ≤ R
      rw [inv_mul_cancel_left]
      exact (size_le E s).trans (lenS.trans (len.trans_le (diam _ hx _ hy)))
    have near₃ : dist E g h ≤ 1 := physical_origin_at_distance_at_most_one a g t
    have near : dist E p.val h ≤ 2*R+1 := by
      have one := (wordMetric E).triangle p.val x.val g
      have two := (wordMetric E).triangle p.val g h
      change dist E p.val g ≤ dist E p.val x.val+dist E x.val g at one
      change dist E p.val h ≤ dist E p.val g+dist E g h at two
      omega
    let z := (a,p.val⁻¹*h)
    have original : label z = ⟨a,q⟩ := by
      change (⟨a,QuotientGroup.mk (p.val*(p.val⁻¹*h))⟩ : PhysicalWall E) = ⟨a,q⟩
      rw [mul_inv_cancel_left]
      exact congrArg (Sigma.mk a) where_
    exact Finset.mem_image.mpr ⟨z,Finset.mem_product.mpr
      ⟨Finset.mem_univ a,(finite_ball E (2*R+1)).mem_toFinset.mpr near⟩,original⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.shared_wall_cuts_projection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.uniformly_finite_shared_physical_walls
