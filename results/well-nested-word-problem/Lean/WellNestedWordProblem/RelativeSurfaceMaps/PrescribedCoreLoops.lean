import WellNestedWordProblem.RelativeSurfaceMaps.FreePairCore
import WellNestedWordProblem.RelativeSurfaceMaps.FiniteSchreierModel
import WNBassMarkedPorts

/-! The prescribed words lift at their given phases in a finite
Schreier subgraph carrying exactly the image of the source pair. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets
open scoped BigOperators

noncomputable section

variable {I J A E : Type} [DecidableEq E]
variable {target : I → FreeGroup E} {rim : J → FreeGroup A} (f : Hom target rim)
variable (word : I → Word E)

def HasPrescribedCoreLoops (M : CoreModel f.hom.range) : Prop :=
  ∀ j, ∃ v : M.V, M.site v = atSheet f.hom.range (f.turn j) ∧
    Route M.src M.dst M.label v v (List.replicate (f.degree j) (word (f.port j))).flatten

/-- Construct one connected finite folded graph containing every
peripheral lift at the prescribed target basepoint and phase. -/
theorem finite_core_with_prescribed_loops [Finite E] [Fintype A] [Fintype J]
    (reads : ∀ i, FreeGroup.mk (word i) = target i) :
    ∃ M : CoreModel f.hom.range, HasPrescribedCoreLoops f word M := by
  classical
  let H := f.hom.range
  let lap (j : J) := (List.replicate (f.degree j) (word (f.port j))).flatten
  let bound (j : J) := FreeGroup.norm (f.turn j) + (lap j).length
  let radius := Finset.univ.sup bound
  have fg : H.FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective f.hom.rangeRestrict_surjective)
  obtain ⟨R, enlarged, tree, root, folded, image, _⟩ := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.realizes H fg radius
  let M : CoreModel H :=
    { V := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.V H R
      E := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.E H R
      src := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.src H R
      dst := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.dst H R
      label := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.label H R
      tree := tree
      folded := folded
      site := Subtype.val
      injective := Subtype.val_injective
      edge := fun _ => rfl
      offset := 1
      base_site := by rw [root]; rfl
      image := by
        have trivial : (MulAut.conj (1 : FreeGroup E)).toMonoidHom = MonoidHom.id _ := by
          apply MonoidHom.ext
          intro g
          change 1 * g * 1⁻¹ = g
          simp
        rw [trivial, Subgroup.map_id]
        exact image }
  refine ⟨M, fun j => ?_⟩
  have size : FreeGroup.norm (f.turn j) + (lap j).length ≤ R :=
    (Finset.le_sup (f := bound) (Finset.mem_univ j)).trans enlarged
  let v := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.state H R (f.turn j) (by omega)
  have value : eval (lap j) = target (f.port j) ^ f.degree j := by
    rw [← mk_eval]
    change FreeGroup.mk (List.replicate (f.degree j) (word (f.port j))).flatten = _
    rw [← FreeGroup.pow_mk, reads]
  have sameSheet : atSheet H (f.turn j) = atSheet H (f.turn j * eval (lap j)) := by
    apply (WellNestedWordProblem.GraphPair.Whitehead.Sheets.same H).mpr
    rw [value]
    exact ⟨signed (f.sign j) (rim j), positive_peripheral_read f j⟩
  have length : FreeGroup.norm (eval (lap j)) ≤ (lap j).length := by
    rw [← mk_eval]
    exact FreeGroup.norm_mk_le
  have endBound : FreeGroup.norm (f.turn j * eval (lap j)) ≤ R :=
    (FreeGroup.norm_mul_le _ _).trans ((Nat.add_le_add_left length _).trans size)
  let u := WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.state H R (f.turn j * eval (lap j)) endBound
  have sameVertex : u = v := Subtype.ext sameSheet.symm
  have path : WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.Traces H R v u (lap j) :=
    WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall.trace H R (f.turn j) (lap j) size
  rw [sameVertex] at path
  exact ⟨v, rfl, path⟩


omit [DecidableEq E] in
/-- Distinct source boundaries of the same target port have disjoint
marked cosets at every whole lap of that port. -/
theorem prescribed_lap_disjoint (j k : J) (port : f.port j = f.port k) (n m : ℤ)
    (hit : atSheet f.hom.range (f.turn j * target (f.port j) ^ n) =
      atSheet f.hom.range (f.turn k * target (f.port k) ^ m)) : j = k := by
  obtain ⟨x, eq⟩ := (WellNestedWordProblem.GraphPair.Whitehead.Sheets.same f.hom.range).mp hit
  have inside : (f.turn k)⁻¹ * f.hom x * f.turn j ∈ Subgroup.zpowers (target (f.port k)) := by
    refine ⟨m - n, ?_⟩
    change target (f.port k) ^ (m - n) = _
    rw [eq, port, mul_inv_rev, zpow_sub]
    group
  exact (f.essential j k x port inside).1


omit [DecidableEq E] in
/-- Before its degree-many laps are completed, a marked peripheral
does not revisit its starting phase in the Schreier graph. -/
theorem prescribed_lap_injective (j : J) (live : ¬IsOfFinOrder (target (f.port j))) :
    Function.Injective (fun n : Fin (f.degree j) =>
      atSheet f.hom.range (f.turn j * target (f.port j) ^ (n.val : ℤ))) := by
  classical
  intro m n hit
  let a := target (f.port j)
  let t := f.turn j
  have member := (WellNestedWordProblem.GraphPair.Whitehead.Sheets.same f.hom.range).mp hit
  have read : t * a ^ ((n.val : ℤ) - (m.val : ℤ)) * t⁻¹ =
      (t * a ^ (n.val : ℤ)) * (t * a ^ (m.val : ℤ))⁻¹ := by
    rw [zpow_sub, mul_inv_rev]
    group
  rw [← read] at member
  have divisible := (power_in_peripheral_image f j live ((n.val : ℤ) - (m.val : ℤ))).mp member
  have congr : (n.val : ℤ) % (f.degree j : ℤ) = (m.val : ℤ) % (f.degree j : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp divisible)
  have hn : (n.val : ℤ) < (f.degree j : ℤ) := by exact_mod_cast n.isLt
  have hm : (m.val : ℤ) < (f.degree j : ℤ) := by exact_mod_cast m.isLt
  rw [Int.emod_eq_of_lt (by omega) hn, Int.emod_eq_of_lt (by omega) hm] at congr
  exact Fin.ext (by exact_mod_cast congr.symm)

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.finite_core_with_prescribed_loops

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.prescribed_lap_disjoint

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.prescribed_lap_injective
