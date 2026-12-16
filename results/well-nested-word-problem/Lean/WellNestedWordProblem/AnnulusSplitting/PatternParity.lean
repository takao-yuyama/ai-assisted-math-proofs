import WNVoltageAdditiveCocycle
import WellNestedWordProblem.AnnulusSplitting.MinimalEmbeddedPattern
import WellNestedWordProblem.AnnulusSplitting.PatternCocycle
import Mathlib.Data.ZMod.Basic

/-! For a finite normal pattern with one marker per edge, crossing parity is
an additive triangle cocycle. A vertex potential coorients the pattern. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.LiftedCell Voltage
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction

variable {V G P : Type} [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)

/-- Count marked crossings on a directed edge modulo two. -/
def patternParity (x y : V × Geometry.Schreier.Vertex a) : ZMod 2 :=
  (s.signedEdgeCrossing (fun _ _ => 1) x y : ℤ)

private theorem patternParity_symm (x y : V × Geometry.Schreier.Vertex a) :
    patternParity s y x = patternParity s x y := by
  unfold patternParity NormalType.signedEdgeCrossing
  congr 1
  apply finsum_congr
  intro p
  have same : ((s.edge p).HasVertex y ∧ (s.edge p).HasVertex x ∧ y.1 ≠ x.1) ↔
    (s.edge p).HasVertex x ∧ (s.edge p).HasVertex y ∧ x.1 ≠ y.1 := by
    simp only [ne_comm (a := y.1) (b := x.1)]
    tauto
  by_cases on : (s.edge p).HasVertex x ∧ (s.edge p).HasVertex y ∧ x.1 ≠ y.1
  · simp [NormalType.pointCrossing, on, same.mpr on]
  · simp [NormalType.pointCrossing, on, mt same.mp on]

private theorem patternParity_diag (x : V × Geometry.Schreier.Vertex a) : patternParity s x x = 0 := by
  simp [patternParity]

private theorem unitCrossing_eq_card_faceGerms [Finite P]
    {f : CoverCell v a 3} {x y z : V × Geometry.Schreier.Vertex a} (corners : f.base.val = {x.1, y.1, z.1})
    (fx : f.HasVertex x) (fy : f.HasVertex y) (fz : f.HasVertex z)
    (xy : x.1 ≠ y.1) (yz : y.1 ≠ z.1) (zx : z.1 ≠ x.1) :
    s.signedEdgeCrossing (fun _ _ => 1) x y + s.signedEdgeCrossing (fun _ _ => 1) y z +
      s.signedEdgeCrossing (fun _ _ => 1) z x = (Nat.card (s.faceGerms f) : ℤ) := by
  classical
  let _ : Fintype (s.faceGerms f) := Fintype.ofFinite _
  rw [s.signedEdgeCrossing_eq_faceGermSum _ fx fy, s.signedEdgeCrossing_eq_faceGermSum _ fy fz,
    s.signedEdgeCrossing_eq_faceGermSum _ fz fx, Nat.card_eq_fintype_card]
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : s.faceGerms f, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro g _
      exact s.unitPointCrossing_boundary g.val (g.property.symm ▸ corners)
        (g.property.symm ▸ fx) (g.property.symm ▸ fy) (g.property.symm ▸ fz) xy yz zx
    _ = _ := by simp

private theorem faceGerms_card_eq_zero_or_two [Finite P] (injective : Function.Injective s.edge)
    (f : CoverCell v a 3) : Nat.card (s.faceGerms f) = 0 ∨ Nat.card (s.faceGerms f) = 2 := by
  classical
  let _ : Fintype (s.faceGerms f) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_cases present : Nonempty (s.faceGerms f)
  · obtain ⟨g⟩ := present
    let h : s.faceGerms f := ⟨s.other g.val, (s.other_face g.val).trans g.property⟩
    have pair : (Finset.univ : Finset (s.faceGerms f)) = {g, h} := by
      ext d
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact (unique_arc_in_face_of_edge_injective injective
        (d.property.trans g.property.symm)).imp Subtype.ext Subtype.ext
    have two := Finset.card_pair (show g ≠ h from fun eq => (s.other_ne g.val)
      (congrArg Subtype.val eq).symm)
    exact Or.inr ((congrArg Finset.card pair).trans two)
  · let _ : IsEmpty (s.faceGerms f) := not_nonempty_iff.mp present
    exact Or.inl Fintype.card_eq_zero

/-- The marked-edge parity has zero sum around every lifted triangle. -/
def patternParityCocycle [Finite P] (injective : Function.Injective s.edge) :
    v.AdditiveCocycle (Geometry.Schreier.Vertex a) (ZMod 2) where
  value := patternParity s
  triangle := by
    intro i j k face t
    by_cases ij : i = j
    · subst j
      simp [v.self, rightAct_one, patternParity_diag]
    by_cases jk : j = k
    · subst k
      simp [patternParity_diag]
    by_cases ik : i = k
    · subst k
      rw [v.self, rightAct_one, patternParity_symm s (i, t), patternParity_diag]
      rw [← two_mul]
      have zero : (2 : ZMod 2) = 0 := by decide
      rw [zero, zero_mul]
    let cell : Cell K 3 := ⟨{i, j, k}, face, by
      rw [Finset.card_insert_of_notMem (by simp [ij, ik]), Finset.card_pair jk]⟩
    let root : cell.val := ⟨i, by simp [cell]⟩
    let f := atSheet v cell root t
    have fx : f.HasVertex (i, t) := ⟨root.property, atSheet_root v cell root t⟩
    have fy : f.HasVertex (j, rightAct (v.value i j) t) := ⟨by simp [f, atSheet, cell], rfl⟩
    have fz : f.HasVertex (k, rightAct (v.value i k) t) := ⟨by simp [f, atSheet, cell], rfl⟩
    have sum := unitCrossing_eq_card_faceGerms s rfl fx fy fz ij jk (Ne.symm ik)
    have vanish : patternParity s (i, t) (j, rightAct (v.value i j) t) +
        patternParity s (j, rightAct (v.value i j) t) (k, rightAct (v.value i k) t) +
        patternParity s (k, rightAct (v.value i k) t) (i, t) = 0 := by
      have cast := congrArg (fun r : ℤ => (r : ZMod 2)) sum
      rcases faceGerms_card_eq_zero_or_two s injective f with empty | pair
      · simpa only [patternParity, Int.cast_add, empty, Nat.cast_zero, Int.cast_zero] using cast
      · rw [pair] at cast
        simpa only [patternParity, Int.cast_add] using
          cast.trans (show ((2 : ℤ) : ZMod 2) = 0 by decide)
    rw [patternParity_symm s (i, t)] at vanish
    have two_zero (x : ZMod 2) : x + x = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    let c := patternParity s (i, t) (k, rightAct (v.value i k) t)
    have sumWithC := congrArg (fun x : ZMod 2 => x + c) vanish
    change (_ + _ + c) + c = 0 + c at sumWithC
    simpa only [add_assoc _ c c, two_zero, add_zero, zero_add] using sumWithC

theorem patternParity_eq_one_iff (injective : Function.Injective s.edge)
    {x y : V × Geometry.Schreier.Vertex a} (ne : x.1 ≠ y.1) :
    patternParity s x y = 1 ↔ ∃ p, (s.edge p).HasVertex x ∧ (s.edge p).HasVertex y := by
  classical
  constructor
  · intro one
    by_contra noMarker
    have zero : s.signedEdgeCrossing (fun _ _ => 1) x y = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro p
      have absent : ¬ ((s.edge p).HasVertex x ∧ (s.edge p).HasVertex y ∧ x.1 ≠ y.1) :=
        fun h => noMarker ⟨p, h.1, h.2.1⟩
      simp [NormalType.pointCrossing, absent]
    simp [patternParity, zero] at one
  · rintro ⟨p, hx, hy⟩
    have sum : s.signedEdgeCrossing (fun _ _ => 1) x y = 1 := by
      unfold NormalType.signedEdgeCrossing
      rw [finsum_eq_single _ p]
      · simp [NormalType.pointCrossing, hx, hy, ne]
      · intro q different
        have absent : ¬ ((s.edge q).HasVertex x ∧ (s.edge q).HasVertex y ∧ x.1 ≠ y.1) :=
          fun h => different (injective (NormalType.edge_eq_of_two_endpoints h.1 h.2.1 hx hy ne))
        simp [NormalType.pointCrossing, absent]
    simp [patternParity, sum]

theorem exists_coorientation_of_patternParity_potential (injective : Function.Injective s.edge)
    (H : V × Geometry.Schreier.Vertex a → ZMod 2)
    (along : ∀ ⦃x y⦄, (liftedGraph v a).Adj x y → patternParity s x y = H y - H x) :
    ∃ sign, s.Coorientation sign := by
  classical
  let sign (p : P) (i : V) : ℤ :=
    if hi : i ∈ (s.edge p).base.val then
      if H (i, (s.edge p).sheet ⟨i, hi⟩) = 0 then 1 else -1 else 1
  refine ⟨sign, ⟨?_, ?_, ?_⟩⟩
  · intro p i hi
    simp only [sign, dite_eq_left hi]
    split_ifs <;> simp
  · intro p i j hi hj different
    let x := liftedCellVertex v a (s.edge p) ⟨i, hi⟩
    let y := liftedCellVertex v a (s.edge p) ⟨j, hj⟩
    have adjacency : (liftedGraph v a).Adj x y :=
      liftedCellVertex_adj v a (f := s.edge p) (fun eq => different (congrArg Subtype.val eq))
    have marked : patternParity s x y = 1 :=
      (patternParity_eq_one_iff s injective (x := x) (y := y) different).mpr ⟨p, ⟨hi, rfl⟩, ⟨hj, rfl⟩⟩
    have distinct : H x ≠ H y := by
      intro same
      have result := along adjacency
      rw [← same, sub_self, marked] at result
      exact one_ne_zero result
    have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases binary (H x) with zeroX | oneX <;> rcases binary (H y) with zeroY | oneY
    · exact (distinct (zeroX.trans zeroY.symm)).elim
    · simp [sign, hi, hj, ← show H x = H (i, (s.edge p).sheet ⟨i, hi⟩) from rfl,
        ← show H y = H (j, (s.edge p).sheet ⟨j, hj⟩) from rfl, zeroX, oneY]
    · simp [sign, hi, hj, ← show H x = H (i, (s.edge p).sheet ⟨i, hi⟩) from rfl,
        ← show H y = H (j, (s.edge p).sheet ⟨j, hj⟩) from rfl, oneX, zeroY]
    · exact (distinct (oneX.trans oneY.symm)).elim
  · intro g i hi hj
    have first := g.property.sheet_eq ⟨i, hi⟩
    have other := (s.other_incidence g).sheet_eq ⟨i, hj⟩
    have same : (s.edge g.vertex).sheet ⟨i, hi⟩ = (s.edge (s.other g).vertex).sheet ⟨i, hj⟩ :=
      first.symm.trans other
    simp only [sign, dite_eq_left hi, dite_eq_left hj, same]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.patternParityCocycle
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_coorientation_of_patternParity_potential
