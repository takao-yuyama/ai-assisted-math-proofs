import WellNestedWordProblem.MalnormalSpecialQuotients.GateNearIntersection

/-! Distance to a gated carrier is nondecreasing along a
geodesic departing from the carrier. If a geodesic has exited
a specified neighbourhood on both sides, that carrier can
only be encountered near the geodesic inside the middle window. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V : Type} {D : Distance V} {S : Set V}

theorem gate_distance_monotone_from_carrier {x y z u v : V}
    (from_ : x∈S) (gy : Gate D S y u) (gz : Gate D S z v)
    (between : D.d x y+D.d y z=D.d x z) :
    D.d y u≤D.d z v := by
  have readY := gy.2 x from_
  have readZ := gz.2 x from_
  have carried := gz.2 u gy.1
  have fold := D.triangle z y u
  have tri := D.triangle x u v
  have nonexpansive := gate_nonexpansive gy gz
  rw [D.symm y x,D.symm u x] at readY
  rw [D.symm z x,D.symm v x] at readZ
  rw [D.symm v u] at carried
  rw [D.symm z y] at fold
  omega

theorem neighborhood_along_arc_from_carrier (gated : Gated D S) (p : Arc D) (κ : ℕ)
    {i j k : ℕ} (ij : i≤j) (jk : j≤k) (valid : k≤p.n)
    (start : p.v i∈S) (near : p.v k∈Superconvex.neighborhood D S κ) :
    p.v j∈Superconvex.neighborhood D S κ := by
  obtain ⟨u,gu⟩ := gated (p.v j)
  obtain ⟨v,gv⟩ := gated (p.v k)
  obtain ⟨z,hz,close⟩ := near
  have read := gv.2 z hz
  have bet : D.d (p.v i) (p.v j)+D.d (p.v j) (p.v k)=D.d (p.v i) (p.v k) := by
    rw [p.iso i j ij (jk.trans valid),p.iso j k jk valid,p.iso i k (ij.trans jk) valid]
    omega
  have mono := gate_distance_monotone_from_carrier start gu gv bet
  exact ⟨u,gu.1,by omega⟩

theorem neighborhood_along_arc_towards_carrier (gated : Gated D S) (p : Arc D) (κ : ℕ)
    {i j k : ℕ} (ij : i≤j) (jk : j≤k) (valid : k≤p.n)
    (finish : p.v k∈S) (near : p.v i∈Superconvex.neighborhood D S κ) :
    p.v j∈Superconvex.neighborhood D S κ := by
  obtain ⟨u,gu⟩ := gated (p.v j)
  obtain ⟨v,gv⟩ := gated (p.v i)
  obtain ⟨z,hz,close⟩ := near
  have read := gv.2 z hz
  have bet : D.d (p.v k) (p.v j)+D.d (p.v j) (p.v i)=D.d (p.v k) (p.v i) := by
    rw [D.symm (p.v k) (p.v j),D.symm (p.v j) (p.v i),D.symm (p.v k) (p.v i),
      p.iso i j ij (jk.trans valid),p.iso j k jk valid,p.iso i k (ij.trans jk) valid]
    omega
  have mono := gate_distance_monotone_from_carrier finish gu gv bet
  exact ⟨u,gu.1,by omega⟩

theorem contact_index_within_wall_window (gated : Gated D S) (p : Arc D) (κ : ℕ)
    {left middle right j : ℕ} (before : left≤middle) (after : middle≤right)
    (bounds : right≤p.n) (valid : j≤p.n) (onWall : p.v middle∈S)
    (farL : p.v left∉Superconvex.neighborhood D S κ) (farR : p.v right∉Superconvex.neighborhood D S κ)
    (near : p.v j∈Superconvex.neighborhood D S κ) :
    left<j ∧ j<right := by
  constructor
  · by_contra! early
    exact farL (neighborhood_along_arc_towards_carrier gated p κ early before (after.trans bounds) onWall near)
  · by_contra! late
    exact farR (neighborhood_along_arc_from_carrier gated p κ after late valid onWall near)

end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.contact_index_within_wall_window
