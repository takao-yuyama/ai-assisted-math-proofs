import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedIntersectionCover
import WNGeometryPolygonTracking

/-! Uniformly bounded convex thickenings in a hyperbolic Artin
development, for arbitrary quasiconvex subsets and in particular
for two convex carriers with a common site. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
noncomputable section

variable {L V : Type} [Fintype L] {E : L→L→Prop} (X : Local E V) (o : V)

def developedHull (A : Set (sites X o)) : Set (sites X o) :=
  {x | x.val∈hull E (Subtype.val '' A)}

theorem subset_developed_hull (A : Set (sites X o)) : A⊆developedHull X o A :=
  fun x hx => in_hull E _ ⟨x,hx,rfl⟩

theorem convex_developed_hull (A : Set (sites X o)) :
    GateBridge.Convex (metric X o) (developedHull X o A) := by
  intro x hx y hy z between
  exact ArtinHull.convex E (Subtype.val '' A) hx hy z.val between

theorem deck_preserves_developed_hull (A : Set (sites X o)) (g : loops X o) :
    letI := Development.deck X o
    (∀ x∈A, g • x∈A) → ∀ x∈developedHull X o A, g • x∈developedHull X o A := by
  let _ := Development.deck X o
  intro stable x hx
  apply hull_move _ g.val ?_ hx
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨g • z,stable z hz,rfl⟩

theorem developed_hull_in_bounded_neighborhood (C Q : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A : Set (sites X o)) (occupied : A.Nonempty) (qc : SetConvex (metric X o) A Q) :
    ∀ v∈developedHull X o A, ∃ y∈A, (metric X o).d v y≤Fintype.card L*(C+Q) := by
  let D := metric X o
  let S : Set (Canonical.Artin E) := Subtype.val '' A
  have nonempty : S.Nonempty := occupied.image Subtype.val
  have fill (x z v : Canonical.Artin E) (hx : x∈S) (hz : z∈S) (bt : interval E x v z) :
      ∃ y∈S, ArtinWords.dist E v y≤C+Q := by
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨z,hz,rfl⟩ := hz
    let w : sites X o := ⟨v,metric_convex X o x.property z.property bt⟩
    obtain ⟨y,hy,ds⟩ := interval_close D (geodesic X o) C hyp A Q qc hx hz (v := w) bt
    exact ⟨y.val,⟨y,hy,rfl⟩,ds⟩
  intro v hv
  obtain ⟨_,⟨y,hy,rfl⟩,ds⟩ := bounded_hull E S nonempty (C+Q)
    (fun x hx z hz v b => fill x z v hx hz b) v.val hv
  exact ⟨y,hy,ds⟩

omit [Fintype L] in
theorem convex_union_quasiconvex (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A B : Set (sites X o))
    (cA : GateBridge.Convex (metric X o) A) (cB : GateBridge.Convex (metric X o) B)
    (contact : (A∩B).Nonempty) :
    SetConvex (metric X o) (A∪B) (2*C) := by
  let D := metric X o
  obtain ⟨w,inA,inB⟩ := contact
  have along (S : Set (sites X o)) (cv : GateBridge.Convex D S)
      (sub : S⊆A∪B) {x y : sites X o} (hx : x∈S) (hy : y∈S) :
        ArcNear D (A∪B) x y 0 := by
    intro p left right k cap
    have bt : D.d x (p.v k)+D.d (p.v k) y=D.d x y := by
      rw [←left,←right,p.from_first k cap,p.to_last k cap,p.endpoints]
      omega
    exact ⟨p.v k,sub (cv x hx y hy (p.v k) bt),by rw [D.refl]⟩
  intro p init finish k cap
  have goA {x y : sites X o} (hx : x∈A) (hy : y∈A) := along A cA (fun _ h => Or.inl h) hx hy
  have goB {x y : sites X o} (hx : x∈B) (hy : y∈B) := along B cB (fun _ h => Or.inr h) hx hy
  rcases init with a|b <;> rcases finish with a'|b'
  · obtain ⟨z,hz,h⟩ := goA a a' p rfl rfl k cap
    exact ⟨z,hz,h.trans (Nat.zero_le _)⟩
  · simpa only [Nat.zero_add] using
      join_near (geodesic X o) C hyp (A∪B) _ w _ 0 (goA a inA) (goB inB b') p rfl rfl k cap
  · simpa only [Nat.zero_add] using
      join_near (geodesic X o) C hyp (A∪B) _ w _ 0 (goB b inB) (goA inA a') p rfl rfl k cap
  · obtain ⟨z,hz,h⟩ := goB b b' p rfl rfl k cap
    exact ⟨z,hz,h.trans (Nat.zero_le _)⟩

theorem bounded_thickening_of_intersecting_carriers (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A B : Set (sites X o))
    (cA : GateBridge.Convex (metric X o) A) (cB : GateBridge.Convex (metric X o) B)
    (contact : (A∩B).Nonempty) :
    (A∪B)⊆developedHull X o (A∪B) ∧ GateBridge.Convex (metric X o) (developedHull X o (A∪B)) ∧
      ∀ v∈developedHull X o (A∪B), ∃ y∈A∪B, (metric X o).d v y≤Fintype.card L*(3*C) := by
  refine ⟨subset_developed_hull X o _,convex_developed_hull X o _,?_⟩
  have occupied : (A∪B).Nonempty := contact.mono (fun _ h => Or.inl h.1)
  intro v hv
  have near := developed_hull_in_bounded_neighborhood X o C (2*C) hyp (A∪B)
    occupied (convex_union_quasiconvex X o C hyp A B cA cB contact) v hv
  simpa only [show C+2*C=3*C by omega] using near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.bounded_thickening_of_intersecting_carriers
