import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity
import WNGeometryTriangleTrimming

/-! A locally finite horizontal wall family with proper separation
contains a wall cutting any sufficiently long interval far from
both ends. Its signs at those ends survive bounded perturbations. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.Geometry.TriangleCore
variable {W V : Type} {D : Distance V}
variable (side : W→V→Bool) (support : W→Set V)

def wallNearSite (D : Distance V) (support : W→Set V) (R : ℕ) (x : V) : Set W :=
  {w | ∃ z∈support w,D.d x z≤R}

theorem equal_sign_near_away_from_support
    (geo : Geodesic D) (crossing : ∀ w x y,D.d x y=1 → side w x≠side w y → x∈support w ∨ y∈support w)
    {w : W} {x y : V} {R : ℕ} (far : w∉wallNearSite D support R x) (distance : D.d x y≤R) :
    side w x=side w y := by
  obtain ⟨a,first,last,len⟩ := geo x y
  have away (i : ℕ) (hi : i≤a.n) : a.v i∉support w := by
    intro hit
    have meter : D.d x (a.v i)=i := by rw [←first,a.from_first i hi]
    exact far ⟨a.v i,hit,meter.trans_le (hi.trans (len.trans_le distance))⟩
  have flat (i : ℕ) (hi : i≤a.n) : side w a.first=side w (a.v i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      apply (ih (by omega)).trans
      by_contra diff
      have step : D.d (a.v i) (a.v (i+1))=1 := by rw [a.iso i (i+1) (by omega) hi]; omega
      rcases crossing w _ _ step diff with left|right
      · exact away i (by omega) left
      · exact away (i+1) hi right
  have eq := flat a.n le_rfl
  change side w a.first=side w a.last at eq
  rwa [first,last] at eq

theorem robust_horizontal_cuts_in_family {I : Type} (geo : Geodesic D)
    (horizontal : I→Set W) (U : I→Set V)
    (crossing : ∀ w x y,D.d x y=1 → side w x≠side w y → x∈support w ∨ y∈support w)
    (finiteNear : ∀ x R,(wallNearSite D support R x).Finite)
    (boundedNear : ∀ R,∃ M,∀ x,(wallNearSite D support R x).ncard≤M)
    (separates : ∀ M,∃ L,∀ i,∀ x∈U i,∀ y∈U i,L<D.d x y → M<(horizontal i∩physicalSeparators side x y).ncard) :
    ∀ R,∃ L,∀ i,∀ x∈U i,∀ y∈U i,L<D.d x y → ∃ w∈horizontal i,
      w∉wallNearSite D support R x ∧ w∉wallNearSite D support R y ∧
      ∀ x' y',D.d x x'≤R → D.d y y'≤R → side w x'≠side w y' := by
  intro R
  obtain ⟨M,nearBound⟩ := boundedNear R
  obtain ⟨L,long⟩ := separates (2*M)
  refine ⟨L,?_⟩
  intro i x hxU y hyU far
  have witness : ∃ w∈horizontal i∩physicalSeparators side x y,
      w∉wallNearSite D support R x∪wallNearSite D support R y := by
    by_contra! includes
    have card := Set.ncard_le_ncard includes ((finiteNear x R).union (finiteNear y R))
    have bound := (Set.ncard_union_le (wallNearSite D support R x) (wallNearSite D support R y))
    have impossible := long i x hxU y hyU far
    have left := nearBound x
    have right := nearBound y
    omega
  obtain ⟨w,⟨entry,change_⟩,known⟩ := witness
  have hx : w∉wallNearSite D support R x := fun h => known (.inl h)
  have hy : w∉wallNearSite D support R y := fun h => known (.inr h)
  refine ⟨w,entry,hx,hy,fun x' y' nearX nearY same => ?_⟩
  have mirX := equal_sign_near_away_from_support side support geo crossing hx nearX
  have mirY := equal_sign_near_away_from_support side support geo crossing hy nearY
  exact change_ (mirX.trans (same.trans mirY.symm))

theorem robust_horizontal_cut_on (geo : Geodesic D) (horizontal : Set W) (U : Set V)
    (crossing : ∀ w x y,D.d x y=1 → side w x≠side w y → x∈support w ∨ y∈support w)
    (finiteNear : ∀ x R,(wallNearSite D support R x).Finite)
    (boundedNear : ∀ R,∃ M,∀ x,(wallNearSite D support R x).ncard≤M)
    (separates : ∀ M,∃ L,∀ x∈U,∀ y∈U,L<D.d x y → M<(horizontal∩physicalSeparators side x y).ncard) :
    ∀ R,∃ L,∀ x∈U,∀ y∈U,L<D.d x y → ∃ w∈horizontal,
      w∉wallNearSite D support R x ∧ w∉wallNearSite D support R y ∧
      ∀ x' y',D.d x x'≤R → D.d y y'≤R → side w x'≠side w y' := by
  intro R
  obtain ⟨L,cut⟩ := robust_horizontal_cuts_in_family side support geo (fun _ : Unit=>horizontal)
    (fun _=>U) crossing finiteNear boundedNear
    (fun m=>by
      obtain ⟨l,separates⟩ := separates m
      exact ⟨l,fun _=>separates⟩) R
  exact ⟨L,cut ()⟩

theorem robust_horizontal_cut (geo : Geodesic D) (horizontal : Set W)
    (crossing : ∀ w x y,D.d x y=1 → side w x≠side w y → x∈support w ∨ y∈support w)
    (finiteNear : ∀ x R,(wallNearSite D support R x).Finite)
    (boundedNear : ∀ R,∃ M,∀ x,(wallNearSite D support R x).ncard≤M)
    (separates : ∀ M,∃ L,∀ x y,L<D.d x y → M<(horizontal∩physicalSeparators side x y).ncard) :
    ∀ R,∃ L,∀ x y,L<D.d x y → ∃ w∈horizontal,
      w∉wallNearSite D support R x ∧ w∉wallNearSite D support R y ∧
      ∀ x' y',D.d x x'≤R → D.d y y'≤R → side w x'≠side w y' := by
  intro R
  obtain ⟨L,cut⟩ := robust_horizontal_cut_on side support geo horizontal Set.univ crossing finiteNear boundedNear
    (fun M=>by
      obtain ⟨l,separate⟩ := separates M
      exact ⟨l,fun x _ y _ h=>separate x y h⟩) R
  exact ⟨L,fun x y h=>cut x (Set.mem_univ _) y (Set.mem_univ _) h⟩


end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.robust_horizontal_cut
