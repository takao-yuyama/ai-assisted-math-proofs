import WellNestedWordProblem.MalnormalSpecialQuotients.WallContactWindows

/-! A geodesic whose endpoints are near a gated collar stays
within the sum of the two endpoint distances. An interval
inside the overlap of two such windows is therefore bounded
by the overlap constant of the collars. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

variable {V : Type} {D : Distance V}

theorem arc_near_gated_set_of_near_endpoints {S : Set V} (gated : Gated D S) (p : Arc D)
    {i j k r s : ℕ} (ij : i≤j) (jk : j≤k) (valid : k≤p.n)
    (nearL : p.v i∈Superconvex.neighborhood D S r) (nearR : p.v k∈Superconvex.neighborhood D S s) :
    p.v j∈Superconvex.neighborhood D S (r+s) := by
  obtain ⟨u,hu,closeU⟩ := nearL
  obtain ⟨v,hv,closeV⟩ := nearR
  obtain ⟨w,gate⟩ := gated (p.v j)
  refine ⟨w,gate.1,?_⟩
  have readU := gate.2 u hu
  have readV := gate.2 v hv
  have near₁ := D.triangle (p.v j) (p.v i) u
  have near₂ := D.triangle (p.v j) (p.v k) v
  have open₁ := D.triangle (p.v i) u (p.v k)
  have open₂ := D.triangle u v (p.v k)
  have bridge := D.triangle u w v
  have geodesic : D.d (p.v i) (p.v j)+D.d (p.v j) (p.v k)=D.d (p.v i) (p.v k) := by
    rw [p.iso i j ij (jk.trans valid),p.iso j k jk valid,p.iso i k (ij.trans jk) valid]
    omega
  rw [D.symm (p.v j) (p.v i)] at near₁
  rw [D.symm v (p.v k)] at open₂
  rw [D.symm u w] at bridge
  omega

theorem overlapping_collar_windows_bound {A B : Set V}
    (gatedA : Gated D A) (gatedB : Gated D B) (p : Arc D) (κ L : ℕ)
    (overlap : OverlapBound D A B (2*κ) L)
    {a b c d left right : ℕ} (aL : a≤left) (cL : c≤left) (order : left≤right)
    (Rb : right≤b) (Rd : right≤d) (bb : b≤p.n) (dd : d≤p.n)
    (atA₁ : p.v a∈Superconvex.neighborhood D A κ) (atA₂ : p.v b∈Superconvex.neighborhood D A κ)
    (atB₁ : p.v c∈Superconvex.neighborhood D B κ) (atB₂ : p.v d∈Superconvex.neighborhood D B κ) :
    right-left≤L := by
  have point (j : ℕ) (lo : left≤j) (hi : j≤right) :
      p.v j∈Superconvex.neighborhood D A (2*κ)∩Superconvex.neighborhood D B (2*κ) := by
    rw [two_mul]
    exact ⟨arc_near_gated_set_of_near_endpoints gatedA p (aL.trans lo) (hi.trans Rb) bb atA₁ atA₂,
      arc_near_gated_set_of_near_endpoints gatedB p (cL.trans lo) (hi.trans Rd) dd atB₁ atB₂⟩
  have dxy := overlap _ (point left le_rfl order) _ (point right order le_rfl)
  rwa [p.iso left right order (Rb.trans bb)] at dxy

theorem large_second_turn_cannot_start_deep_in_first_collar {A B H : Set V}
    (gatedA : Gated D A) (gatedB : Gated D B) (gatedH : Gated D H)
    (p : Arc D) (κ L : ℕ) (overlap : OverlapBound D A B (2*κ) L)
    {a left mid right b s t : ℕ}
    (aL : a+L≤left) (leftMid : left≤mid) (midRight : mid≤right) (Rb : right+L≤b)
    (bb : b≤p.n) (sv : s≤p.n) (tv : t≤p.n)
    (onWall : p.v mid∈H)
    (farL : p.v left∉Superconvex.neighborhood D H κ) (farR : p.v right∉Superconvex.neighborhood D H κ)
    (startNearWall : p.v s∈Superconvex.neighborhood D H κ)
    (atA₁ : p.v a∈Superconvex.neighborhood D A κ) (atA₂ : p.v b∈Superconvex.neighborhood D A κ)
    (atB₁ : p.v s∈Superconvex.neighborhood D B κ) (atB₂ : p.v t∈Superconvex.neighborhood D B κ)
    (long : L<D.d (p.v s) (p.v t)) : False := by
  obtain ⟨start,stop⟩ := contact_index_within_wall_window gatedH p κ leftMid midRight
    (by omega) sv onWall farL farR startNearWall
  rcases Nat.le_total s t with order|order
  · have long_ : L<t-s := by rwa [p.iso s t order tv] at long
    have false_ := overlapping_collar_windows_bound gatedA gatedB p κ L overlap
      (a:=a) (b:=b) (c:=s) (d:=t) (left:=s) (right:=s+L+1) (by omega) le_rfl
      (by omega) (by omega) (by omega) bb tv atA₁ atA₂ atB₁ atB₂
    omega
  · rw [D.symm,p.iso t s order sv] at long
    have false_ := overlapping_collar_windows_bound gatedA gatedB p κ L overlap
      (a:=a) (b:=b) (c:=t) (d:=s) (left:=s-L-1) (right:=s) (by omega) (by omega)
      (by omega) (by omega) le_rfl bb sv atA₁ atA₂ atB₂ atB₁
    omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.large_second_turn_cannot_start_deep_in_first_collar
