import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexChainCorners
import WNGeometryStraightChain

/-! A chain of convex pieces with separated consecutive overlaps
has a short path through the pieces and a uniform neighbourhood
containing every geodesic between the two ends. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic
noncomputable section

variable {V : Type} {D : Distance V}

theorem convex_chain_geometry (geo : Geodesic D) (medians : HasMedians D) (C : ℕ)
    (hyp : Rips.FourPoint D C) (Y : ℕ→Set V) {n : ℕ} (pos : 0<n) {x y : V}
    (start : x∈Y 0) (finish : y∈Y (n-1))
    (convex : ∀ i<n, Convex D (Y i))
    (meet : ∀ i, i+1<n → (Y i∩Y (i+1)).Nonempty)
    (far : ∀ i, 0 < i → i+1 < n → ∀ a∈Y (i-1)∩Y i, ∀ b∈Y i∩Y (i+1), 2*C<D.d a b) :
    (∃ p, ChainPlacement Y n x y p ∧ chainLength D p n≤2*D.d x y) ∧
      ArcNear D (⋃ j : Fin n, Y j.val) x y (10*C) := by
  obtain ⟨p,place,turns⟩ := convex_chain_has_zero_corner_defect medians Y pos start finish convex meet
  have regular (i : ℕ) (lo : 0 < i) (hi : i+1<n) : 2*C<D.d (p i) (p (i+1)) := by
    have l := (place.2.2 (i-1) (by omega)).2
    have r := (place.2.2 i (by omega)).2
    rw [show i-1+1=i by omega] at l
    exact far i lo hi _ ⟨l,(place.2.2 i (by omega)).1⟩ _ ⟨r,(place.2.2 (i+1) hi).1⟩
  have sufficiently : LongInteriorLinks D C p n := by
    intro i lo hi
    have := regular i lo hi
    omega
  have near : ArcNear D (⋃ j : Fin n, Y j.val) (p 0) (p n) (10*C) := by
    apply straight_chain_stays_near geo C hyp _ p n pos turns sufficiently
    intro i hi a first last j hj
    have endpoints := place.2.2 i hi
    have between : D.d (p i) (a.v j)+D.d (a.v j) (p (i+1))=D.d (p i) (p (i+1)) := by
      rw [←first,←last,a.from_first j hj,a.to_last j hj,a.endpoints]
      omega
    refine ⟨a.v j,Set.mem_iUnion.mpr ⟨⟨i,hi⟩,convex i hi _ endpoints.1 _ endpoints.2 _ between⟩,?_⟩
    rw [D.refl]
  have cost := straight_chain_length_bound C hyp p n turns regular
  rw [place.1,place.2.1] at cost near
  exact ⟨⟨p,place,cost⟩,near⟩

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull

theorem developed_has_medians {L V : Type} {E : L→L→Prop} (X : Local E V) (o : V) :
    HasMedians (metric X o) := by
  intro x y z
  obtain ⟨m,xz,xy,yz⟩ := median_exists E z.val x.val y.val
  have comm (a b : Artin E) : dist E a b = dist E b a := (wordMetric E).symm a b
  have between : interval E x.val m y.val := by
    change dist E x.val m+dist E m y.val = dist E x.val y.val
    rw [comm x.val m,comm x.val y.val]
    exact xy
  let mid : sites X o := ⟨m,metric_convex X o x.property y.property between⟩
  refine ⟨mid,between,?_,?_⟩
  · change dist E y.val m+dist E m z.val = dist E y.val z.val
    rw [comm y.val m,Nat.add_comm]
    exact yz
  · change dist E z.val m+dist E m x.val = dist E z.val x.val
    rw [comm z.val m,comm z.val x.val,Nat.add_comm]
    exact xz

end
end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.convex_chain_geometry
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.developed_has_medians
