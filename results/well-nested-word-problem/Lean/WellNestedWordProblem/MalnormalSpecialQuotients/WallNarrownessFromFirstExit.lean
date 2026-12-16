import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood

/-! The first exit from a thickened base carrier is close to both
shared walls when their auxiliary carriers have connected
intersection and the based wall labels are unambiguous nearby. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section
variable {V W C : Type} {D : Distance V}

theorem path_first_exit_from_neighborhood (A : Set V) (R n : ℕ) (p : ℕ→V)
    (begin : p 0∈A) (finish : p n∉Superconvex.neighborhood D A R)
    (step : ∀ i<n, D.d (p i) (p (i+1))≤1) :
    ∃ j≤n, p j∉Superconvex.neighborhood D A R ∧ p j∈Superconvex.neighborhood D A (R+1) := by
  classical
  have existsIndex : ∃ j, p j∉Superconvex.neighborhood D A R := ⟨n,finish⟩
  let j := Nat.find existsIndex
  have within : j≤n := Nat.find_min' existsIndex finish
  have outside : p j∉Superconvex.neighborhood D A R := Nat.find_spec existsIndex
  have positive : j≠0 := by
    intro eq
    apply outside
    rw [eq]
    exact ⟨p 0,begin,(D.refl _).le.trans (Nat.zero_le _)⟩
  let i := j-1
  have low : i<j := by dsimp [i]; omega
  have adjacent : i+1=j := by dsimp [i]; omega
  have inside : p i∈Superconvex.neighborhood D A R := by
    by_contra missing
    exact Nat.find_min existsIndex low missing
  obtain ⟨a,ha,near⟩ := inside
  have dist := step i (low.trans_le within)
  rw [adjacent,D.symm] at dist
  exact ⟨j,within,outside,a,ha,(D.triangle (p j) (p i) a).trans
    (by have h := Nat.add_le_add dist near; omega)⟩

/-- At the first exit, a nearby representative of each coarse wall
must be the actual wall meeting the base carrier. Therefore the
two shared wall carriers have points at distance at most twice
the thickness, independently of the length of the path. -/
theorem shared_walls_near_from_first_exit (A B₁ B₂ : Set V) (wall : W→Set V) (label : W→C)
    (w₁ w₂ : W) (R n : ℕ) (p : ℕ→V)
    (begin : p 0∈A) (finish : p n∉Superconvex.neighborhood D A R)
    (step : ∀ i<n, D.d (p i) (p (i+1))≤1)
    (inPieces : ∀ i≤n, p i∈B₁∩B₂)
    (near₁ : ∀ x∈B₁, x∉Superconvex.neighborhood D A R → x∈Superconvex.neighborhood D A (R+1) →
      ∃ w, label w=label w₁ ∧ ∃ q∈wall w, D.d x q≤R)
    (near₂ : ∀ x∈B₂, x∉Superconvex.neighborhood D A R → x∈Superconvex.neighborhood D A (R+1) →
      ∃ w, label w=label w₂ ∧ ∃ q∈wall w, D.d x q≤R)
    (unique₁ : ∀ w, label w=label w₁ →
      (∃ q∈wall w, q∈Superconvex.neighborhood D A (2*R+1)) → w=w₁)
    (unique₂ : ∀ w, label w=label w₂ →
      (∃ q∈wall w, q∈Superconvex.neighborhood D A (2*R+1)) → w=w₂) :
    ∃ q∈wall w₁, ∃ r∈wall w₂, D.d q r≤2*R := by
  obtain ⟨j,hj,away,⟨a,ha,base⟩⟩ := path_first_exit_from_neighborhood A R n p begin finish step
  have nearness : p j∈Superconvex.neighborhood D A (R+1) := ⟨a,ha,base⟩
  obtain ⟨w,lab,q,hq,qDist⟩ := near₁ (p j) (inPieces j hj).1 away nearness
  obtain ⟨v,lab',r,hr,rDist⟩ := near₂ (p j) (inPieces j hj).2 away nearness
  have close (x : V) (dist : D.d (p j) x≤R) : x∈Superconvex.neighborhood D A (2*R+1) := by
    refine ⟨a,ha,?_⟩
    have tri := D.triangle x (p j) a
    rw [D.symm x (p j)] at tri
    omega
  obtain rfl : w=w₁ := unique₁ w lab ⟨q,hq,close q qDist⟩
  obtain rfl : v=w₂ := unique₂ v lab' ⟨r,hr,close r rDist⟩
  refine ⟨q,hq,r,hr,?_⟩
  have tri := D.triangle q (p j) r
  rw [D.symm q (p j)] at tri
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.shared_walls_near_from_first_exit
