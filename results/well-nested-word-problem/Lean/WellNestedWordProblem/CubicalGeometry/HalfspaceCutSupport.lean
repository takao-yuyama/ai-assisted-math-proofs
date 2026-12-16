import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedWallLinearSeparation
import WNGeometryQuasiconvexTransport

/-! A geodesic excursion out of a halfspace begins and ends on
its cut support. Quasiconvexity of the support and its proximity
to each side give quasiconvexity of the halfspaces themselves. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

variable {V : Type} {D : Distance V}

private theorem sign_change_between (f : ℕ→Bool) {l r : ℕ} (lr : l≤r) (diff : f l≠f r) :
    ∃ j,l≤j ∧ j<r ∧ f j≠f (j+1) := by
  induction r with
  | zero =>
    obtain rfl : l=0 := by omega
    exact (diff rfl).elim
  | succ r ih =>
    by_cases step : f r=f (r+1)
    · have left : l≤r := by
        by_contra! no
        obtain rfl : l=r+1 := by omega
        exact diff rfl
      obtain ⟨j,a,b,flip⟩ := ih left (fun same=>diff (same.trans step))
      exact ⟨j,a,by omega,flip⟩
    · have left : l≤r := by
        by_contra! no
        obtain rfl : l=r+1 := by omega
        exact diff rfl
      exact ⟨r,left,by omega,step⟩

theorem halfspace_quasiconvex_from_cut_support (side : V→Bool) (support : Set V)
    (B Q : ℕ) (qc : SetConvex D support Q)
    (cut : ∀ x y,D.d x y=1 → side x≠side y → x∈support ∨ y∈support)
    (nearSide : ∀ v∈support,∀ d : Bool,∃ z,side z=d ∧ D.d v z≤B)
    (d : Bool) : SetConvex D {x | side x=d} (Q+B) := by
  intro p h₀ h₁ i hi
  change side p.first=d at h₀
  change side p.last=d at h₁
  by_cases yes : side (p.v i)=d
  · exact ⟨p.v i,yes,by rw [D.refl]; omega⟩
  obtain ⟨l,_,li,lFlip⟩ := sign_change_between (side∘p.v) (Nat.zero_le i) (by
    intro eq
    exact yes (eq.symm.trans h₀))
  obtain ⟨r,ir,rn,rFlip⟩ := sign_change_between (side∘p.v) hi (by
    intro eq
    exact yes (eq.trans h₁))
  have step (j : ℕ) (small : j < p.n) : D.d (p.v j) (p.v (j+1))=1 := by
    rw [p.iso j (j+1) (by omega) (by omega)]
    omega
  have left : ∃ h, h ≤ i ∧ p.v h∈support := by
    rcases cut _ _ (step l (by omega)) lFlip with hit|hit
    · exact ⟨l,li.le,hit⟩
    · exact ⟨l+1,li,hit⟩
  have right : ∃ h, i ≤ h ∧ h ≤ p.n ∧ p.v h∈support := by
    rcases cut _ _ (step r rn) rFlip with hit|hit
    · exact ⟨r,ir,rn.le,hit⟩
    · exact ⟨r+1,by omega,rn,hit⟩
  obtain ⟨t,ti,a⟩ := left
  obtain ⟨u,iu,un,b⟩ := right
  let q := Arc.window p t u (ti.trans iu) un
  have first : q.first∈support := (Arc.window_first p t u _ _).symm ▸ a
  have last : q.last∈support := (Arc.window_last p t u _ _).symm ▸ b
  have idx : i-t≤q.n := by change i-t≤u-t; omega
  obtain ⟨v,mem,meet⟩ := qc q first last (i-t) idx
  change D.d (p.v (t+(i-t))) v≤Q at meet
  rw [Nat.add_sub_of_le ti] at meet
  obtain ⟨z,sz,near⟩ := nearSide v mem d
  exact ⟨z,sz,(D.triangle _ _ _).trans (Nat.add_le_add meet near)⟩

end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.halfspace_quasiconvex_from_cut_support
