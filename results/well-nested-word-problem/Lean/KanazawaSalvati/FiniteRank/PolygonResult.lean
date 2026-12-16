import KanazawaSalvati.FiniteRank.FiniteStep
import KanazawaSalvati.FiniteRank.FiniteInduction
import KanazawaSalvati.FiniteRank.RationalPieces
import KanazawaSalvati.FiniteRank.PolygonFork
import KanazawaSalvati.FiniteRank.Observations
import KanazawaSalvati.FiniteRank.Approximation
import KanazawaSalvati.FiniteRank.Stretch

/-! Choose slopes, geometry, and time before choosing the teeth. The final
obstruction is visible at finitely many observations of the parameter. -/
namespace WellNestedWordProblem.MCFG.FiniteRank.Polygon
open WellNestedWordProblem.MCFG.RankThree Set

/-- Input to the finite-word transfer. The level is a finite observation
grid on which no nested balanced array with the prescribed masses exists. -/
structure Obstruction (r : ℕ) where
  curve : PlanePath
  rational : RationalPolygon curve
  continuous : Continuous curve
  closed : curve 0 = curve 7
  duration : ℝ
  rational_duration : duration ∈ rationalParameters
  positive : 0 < duration
  short : duration ≤ 1
  tolerance : ℝ
  tol_pos : 0 < tolerance
  fork : Fork r curve duration tolerance 8
  level : ℕ
  infeasible : ¬ HasObservations r curve (dyadicTimes positive.le level)

theorem Obstruction.polygonal {r : ℕ} (C : Obstruction r) :
    PiecewiseAffineOn (Icc (0:ℝ) 7) C.curve := C.rational.piecewiseAffine

theorem Obstruction.observation_times_rational {r : ℕ} (C : Obstruction r)
    {t : Icc (0:ℝ) C.duration} (ht : t ∈ dyadicTimes C.positive.le C.level) :
    t.val ∈ rationalParameters :=
  dyadicTimes_rational _ _ C.rational_duration ht

/-- Arbitrary prescribed accuracy at the base square. The scalar slope
budget is fixed before choosing the coarse cells used by the fork estimate. -/
theorem exists_obstruction (r : ℕ) (hr : 0 < r) (a : ℝ) (ha : 0 < a) :
    ∃ C : Obstruction r, ∀ x ∈ Icc (0:ℝ) 7, ‖C.curve x-square x‖ ≤ a := by
  obtain ⟨Q,hQ,build⟩ := obstruct_by_rational_layers (@WaveFamily.finite_add_rational_layer) (by norm_num : (0:ℝ) ≤ 8/7) continuous_square
    (fun x _ y _ => square_lip x y) (fun {_ _} _ hab _ hd => square_simple hab hd) r hr
  obtain ⟨η,hη,A,hA,T,hT,hT',E,hE,fork⟩ := uniform_polygon_fork Q hQ
  obtain ⟨d,hpos,hd⟩ := exists_rat_btwn hT
  obtain ⟨cuts,V,unit,jump,close,hcuts,hV⟩ := exists_rational_cell_directions η hη
  have wave (L : ℝ) (hL : 0 < L) := cellWave_family (C := cuts) hL.le
    (fun x _ => unit x) (fun x _ y _ => jump x y)
  have cont (L : ℝ) (hL : 0 < L) (Z : Finset ℝ) (hZ : cuts ⊆ Z) : Continuous (cellWave V L Z) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L,hL.le⟩) (fun x y => cellWave_lip (domain := univ)
      hL.le hZ (fun t _ => unit t) (fun x _ y _ => jump x y) (mem_univ x) (mem_univ y))).continuous
  obtain ⟨F,layers,hF,hzero,hcont,_,hn⟩ := build cuts V (fun {_} hc => hcuts _ hc) wave cont d hpos (hd.le.trans hT') (min A a) (lt_min hA ha)
  have band : Band Q A F := {hF with bounded := fun x hx => (hF.bounded x hx).trans (min_le_left ..)}
  obtain ⟨n,hn'⟩ := hn.exists_dyadic hcont hpos
  have closed : offset square V F 0 = offset square V F 7 := by
    simpa [offset,hF.zero_left,hF.zero_right] using (square_periodic 0).symm
  have fork' : Fork r (offset square V F) d E 8 := fun p a hl =>
    fork cuts V unit jump close band hzero r p a (hl.trans hd.le)
  refine ⟨⟨_,rationalPolygon_offset layers (fun {_} hc => hcuts _ hc) hV jump hcont.continuousOn,
    hcont,closed,d,⟨d,rfl⟩,hpos,hd.le.trans hT',E,hE,fork',n,hn'⟩,?_⟩
  intro x hx
  simpa [offset,norm_smul,Real.norm_eq_abs,unit,abs_of_nonneg (hF.nonneg x hx)] using
    (hF.bounded x hx).trans (min_le_right A a)

theorem Obstruction.missing_stretches {r : ℕ} (C : Obstruction r) :
    ∃ w ∈ MIX, ∀ m > 0, stretch m w ∈ MIX ∧ stretch m w ∉ concatA r :=
  exists_stretch_missing_of_exclusion C.continuous C.closed
    (excludes_fine_walks_of_no_observations C.continuous (C.short.trans (by norm_num))
      C.tol_pos (by norm_num) C.fork C.infeasible)

theorem missing_approximants_square (r : ℕ) (hr : 0 < r) : HasMissingApproximants r square := by
  apply missing_approximants_of_perturbations
  intro a ha
  obtain ⟨C,hC⟩ := exists_obstruction r hr a ha
  exact ⟨C.curve,C.continuous,C.closed,hC,excludes_fine_walks_of_no_observations C.continuous
    (C.short.trans (by norm_num)) C.tol_pos (by norm_num) C.fork C.infeasible⟩

end WellNestedWordProblem.MCFG.FiniteRank.Polygon
