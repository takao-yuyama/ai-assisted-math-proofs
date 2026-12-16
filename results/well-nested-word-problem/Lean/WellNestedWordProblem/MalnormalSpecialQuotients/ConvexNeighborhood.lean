import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexCarrierThickening

/-! A fixed metric neighbourhood of a convex carrier has a bigger
convex thickening with uniform radius and the same deck symmetry. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
noncomputable section
variable {L V : Type} [Fintype L] {E : L→L→Prop} (X : Local E V) (o : V)

def convexNeighborhood (A : Set (sites X o)) (R : ℕ) : Set (sites X o) :=
  developedHull X o (Superconvex.neighborhood (metric X o) A R)

theorem neighborhood_subset_convex_neighborhood (A : Set (sites X o)) (R : ℕ) :
    Superconvex.neighborhood (metric X o) A R⊆convexNeighborhood X o A R :=
  subset_developed_hull X o _

theorem convex_neighborhood_convex (A : Set (sites X o)) (R : ℕ) :
    Convex (metric X o) (convexNeighborhood X o A R) :=
  convex_developed_hull X o _

theorem convex_neighborhood_in_bounded_neighborhood (A : Set (sites X o)) (R C : ℕ)
    (hyp : Rips.FourPoint (metric X o) C) (occupied : A.Nonempty) (cA : Convex (metric X o) A) :
    convexNeighborhood X o A R⊆Superconvex.neighborhood (metric X o) A (Fintype.card L*(2*C+4*R)+R) := by
  let D := metric X o
  let B := Superconvex.neighborhood D A R
  have inside : A⊆B := fun a ha => ⟨a,ha,(D.refl a).le.trans (Nat.zero_le _)⟩
  have qA : SetConvex D A 0 := by
    intro p first last i hi
    have between : D.d p.first (p.v i)+D.d (p.v i) p.last=D.d p.first p.last := by
      rw [p.from_first i hi,p.to_last i hi,p.endpoints]
      omega
    exact ⟨p.v i,cA p.first first p.last last (p.v i) between,(D.refl _).le⟩
  have qB : SetConvex D B (4*R+C) := by
    simpa only [Nat.zero_add] using hausdorff (geodesic X o) C hyp A B 0 R qA
      (fun _ h => h) (fun a ha => ⟨a,inside ha,(D.refl a).le.trans (Nat.zero_le _)⟩)
  intro t ht
  obtain ⟨b,⟨a,ha,close⟩,bound⟩ := developed_hull_in_bounded_neighborhood X o C (4*R+C)
    hyp B (occupied.mono inside) qB t ht
  have read : C+(4*R+C)=2*C+4*R := by omega
  exact ⟨a,ha,(D.triangle ..).trans (Nat.add_le_add (read ▸ bound) close)⟩

theorem deck_preserves_convex_neighborhood (A : Set (sites X o)) (R : ℕ) (g : loops X o) :
    letI := Development.deck X o
    (∀ x∈A, g • x∈A) →
      ∀ x∈convexNeighborhood X o A R, g • x∈convexNeighborhood X o A R := by
  let _ := Development.deck X o
  intro stable
  apply deck_preserves_developed_hull X o
  rintro x ⟨y,hy,dist⟩
  exact ⟨g • y,stable y hy,(ArtinHull.translate_dist g.val x.val y.val).le.trans dist⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.convex_neighborhood_in_bounded_neighborhood
