import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier

/-!
# Finiteness of virtually nilpotent torsion groups

This is the group-theoretic implication used after the growth and torsion arguments.
-/

namespace Edt0lWordProblem

open Subgroup

/-- A finitely generated nilpotent torsion group is finite. -/
theorem finite_of_isNilpotent_of_isMulTorsion (G : Type*) [Group G] [Group.FG G]
    [Group.IsNilpotent G] (hG : IsMulTorsion G) : Finite G := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => Group.FG G → IsMulTorsion G → Finite G) G ?_ ?_ inferInstance hG
  · intro H _ _ _ _
    exact Finite.of_subsingleton
  · intro H _ _ ih hFG hH
    let _ : Group.FG H := hFG
    let π : H →* H ⧸ center H := QuotientGroup.mk' (center H)
    have hπ : Function.Surjective π := QuotientGroup.mk_surjective
    have hquot : Finite (H ⧸ center H) :=
      ih (Group.fg_of_surjective hπ) (IsMulTorsion.of_surjective hπ hH)
    let _ : FiniteIndex (center H) := (finiteIndex_iff_finite_quotient (H := center H)).mpr hquot
    let _ : CommGroup (center H) := Group.commGroupOfCenterEqTop center_eq_top
    have hcenter : Finite (center H) :=
      CommGroup.finite_of_fg_isMulTorsion _ (hH.subgroup _)
    exact (finite_iff_finite_and_finiteIndex (center H)).mpr ⟨hcenter, inferInstance⟩

/-- A finitely generated virtually nilpotent torsion group is finite. -/
theorem finite_of_isVirtuallyNilpotent_of_isMulTorsion (G : Type*) [Group G] [Group.FG G]
    (hN : Group.IsVirtuallyNilpotent G) (hG : IsMulTorsion G) : Finite G := by
  obtain ⟨N, hnil, hindex⟩ := hN
  let _ : Group.IsNilpotent N := hnil
  let _ : FiniteIndex N := hindex
  exact (finite_iff_finite_and_finiteIndex N).mpr
    ⟨finite_of_isNilpotent_of_isMulTorsion N (hG.subgroup N), hindex⟩

end Edt0lWordProblem
