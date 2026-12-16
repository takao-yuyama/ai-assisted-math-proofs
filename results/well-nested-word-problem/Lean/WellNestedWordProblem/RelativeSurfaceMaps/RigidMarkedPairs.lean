import WellNestedWordProblem.RelativeSurfaceMaps.DeletedCoverImprovement
import WellNestedWordProblem.RelativeSurfaceMaps.CleanFlagDeletion
import WellNestedWordProblem.RelativeSurfaceMaps.CoverFlagElevations
import WellNestedWordProblem.RelativeSurfaceMaps.MultipleElevations

/-! The rigid case for an entire marked free group pair follows
directly from the clean-deletion theorem on indexed peripheral lines. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open Monoid WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.TreeRay
open WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts WellNestedWordProblem.SurfaceGraph.Schreier

variable {I E Q B : Type} [Fintype I] [Fintype E] [DecidableEq E]
variable (w : Multiword I E) (min : Minimal w) (live : ∀ i, 0 < (w i).length)

private def baseLine (i : I) : Lines w :=
  lineOf (cyclicNext w) (cyclicDir w) 1 (baseTag w live i)

omit [Fintype E] [DecidableEq E] in
include min in
private theorem base_orbits :
    Function.Bijective (fun i => (⟦baseLine w live i⟧ : MulAction.orbitRel.Quotient (FreeGroup E) (Lines w))) := by
  constructor
  · intro i j eq
    obtain ⟨g,move⟩ := MulAction.orbitRel_apply.mp (Quotient.exact eq)
    have same := congrArg (lineRow w) move
    simpa [baseLine,shift_line,baseTag] using same.symm
  · intro q
    obtain ⟨L,rfl⟩ := Quotient.exists_rep q
    obtain ⟨g,h⟩ := line_representative w live (immersed_multicycle min) L
    exact ⟨lineRow w L, (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,h.symm⟩)).symm⟩

omit [Fintype E] in
include min in
private theorem base_stabilizer (i : I) :
    MulAction.stabilizer (FreeGroup E) (baseLine w live i) = Subgroup.zpowers (eval (w i)) := by
  change MulAction.stabilizer (FreeGroup E) (lineOf (cyclicNext w) (cyclicDir w) 1 (baseTag w live i)) = _
  rw [line_stabilizer _ _ (immersed_multicycle min)]
  change Subgroup.zpowers (elevationWord w (baseTag w live i)) = _
  rw [base_reads w live (immersed_multicycle min)]

private theorem all_carried_of_generator {G X : Type} [Group G] [Group X]
    (φ : G ≃* X) (k : X) (A : Subgroup X) (z : G)
    (inside : k⁻¹ * φ z * k ∈ A) (x : G) (mem : x ∈ Subgroup.zpowers z) :
    k⁻¹ * φ x * k ∈ A := by
  obtain ⟨n,rfl⟩ := mem
  let f := (MulAut.conj k⁻¹).toMonoidHom.comp φ.toMonoidHom
  have read (g : G) : f g = k⁻¹ * φ g * k := by simp [f]
  rw [← read, map_zpow, read]
  exact A.zpow_mem inside _

variable [Group Q] [Fintype Q] [DecidableEq B]
variable (π : FreeGroup E →* Q) (onto : Function.Surjective π)

set_option maxHeartbeats 800000 in
omit [Fintype E] in
include min live in
private theorem deletion_unsplit
    (safe : ∀ (t : Tag w) (q : Sheet π.ker), ¬ splitAfter w π.ker t q)
    (basis : FreeGroup B ≃* π.ker) (e : Cover.Elevation π (fun i => eval (w i))) :
    ¬ HasFreeSplitting (fun j : {j // j ≠ e} =>
      (basis.symm (Cover.rim π onto (fun i => eval (w i)) j.val)).toWord) := by
  classical
  rintro ⟨L,R,gl,gr,nl,nr,split,ports⟩
  let _ := gl
  let _ := gr
  let _ := nl
  let _ := nr
  let a (i : I) := eval (w i)
  let base := baseLine w live
  let flags := Cover.flag π onto a base
  let _ : MulAction π.ker (Lines w) :=
    restrictedLineAction (cyclicNext w) (cyclicDir w) π.ker
  have names := Cover.flag_orbits π onto a base (base_stabilizer w min live) (base_orbits w min live)
  have stabs := Cover.flag_stabilizer π onto a base (base_stabilizer w min live)
  let iso := basis.symm.trans split
  apply indecomposable_deleted_lines w π.ker min safe (flags e) L R iso
  intro x
  obtain ⟨j,near⟩ := names.surjective (⟦x.val⟧ : MulAction.orbitRel.Quotient π.ker (Lines w))
  obtain ⟨h,move⟩ := MulAction.orbitRel_apply.mp (Quotient.exact near.symm)
  have different : j ≠ e := fun eq => x.property ⟨h,congrArg (fun z => h • flags z) eq.symm |>.trans move⟩
  obtain ⟨k,reads⟩ := ports ⟨j,different⟩
  have spell : eval ((basis.symm (Cover.rim π onto a j)).toWord) = basis.symm (Cover.rim π onto a j) := by
    rw [← mk_eval,FreeGroup.mk_toWord]
  change k⁻¹ * split (eval ((basis.symm (Cover.rim π onto a j)).toWord)) * k ∈ Coprod.inl.range ∨
    k⁻¹ * split (eval ((basis.symm (Cover.rim π onto a j)).toWord)) * k ∈ Coprod.inr.range at reads
  rw [spell] at reads
  refine ⟨iso h * k,reads.imp (fun hit => ?_) (fun hit => ?_)⟩ <;>
    intro y fixes
  all_goals
    have stab : h⁻¹ * y * h ∈ Subgroup.zpowers (Cover.rim π onto a j) := by
      have fixy : (y : FreeGroup E) • x.val = x.val := congrArg Subtype.val fixes
      change y • x.val = x.val at fixy
      rw [← move] at fixy
      rw [← stabs j]
      change (h⁻¹ * y * h) • flags j = flags j
      rw [mul_smul,mul_smul,fixy,inv_smul_smul]
    have equal : (iso h * k)⁻¹ * iso y * (iso h * k) =
        k⁻¹ * iso (h⁻¹ * y * h) * k := by
      rw [iso.map_mul,iso.map_mul,iso.map_inv]
      group
    rw [equal]
    exact all_carried_of_generator iso k _ _ hit _ stab

omit [Fintype I] [Fintype E] [DecidableEq E] [Fintype Q] in
private theorem twice_elevations (a : I → FreeGroup E) [Nonempty I]
    (separate : ∀ z : FreeGroup E, ∃ x, ∀ (h : π.ker) (k : ℤ), h.val * z ^ k ≠ x) :
    Nontrivial (Cover.Elevation π a) := by
  let i : I := Classical.arbitrary I
  obtain ⟨x,far⟩ := separate (a i)
  refine ⟨⟨⟨i,QuotientGroup.mk (π x)⟩,⟨i,QuotientGroup.mk 1⟩,fun eq => ?_⟩⟩
  have eqCoset : (QuotientGroup.mk (π x) : Components (π (a i))) = QuotientGroup.mk 1 :=
    eq_of_heq (Sigma.mk.inj eq).2
  have power : π x ∈ Subgroup.zpowers (π (a i)) := by
    simpa using QuotientGroup.leftRel_apply.mp (Quotient.exact eqCoset.symm)
  obtain ⟨k,hk⟩ := power
  change (π (a i)) ^ k = π x at hk
  let h : π.ker := ⟨x * (a i ^ k)⁻¹,by
    change π (x * (a i ^ k)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,hk,mul_inv_cancel]⟩
  exact far h k (inv_mul_cancel_right x (a i ^ k))

include min live in
/-- A minimal marked pair with no cyclic splitting of the two explicit
types and no pants presentation admits a strict Euler improvement. -/
theorem improvement_of_rigid_marking [Nonempty I] [Nontrivial E]
    (unsplit : ¬ HasFreeSplitting w) (na : ¬ RelativeAmalgam w) (nh : ¬ RelativeHNN w)
    (np : ¬ PantsRows w) :
    ∃ S : FreePairFamily (fun i => eval (w i)),
      (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  classical
  obtain ⟨C,normalC,finiteC,clean⟩ := rigid_clean_cover w min unsplit na nh np
  obtain ⟨D,normalD,finiteD,apart⟩ := two_elevations E
  let _ := normalC
  let _ := finiteC
  let _ := normalD
  let _ := finiteD
  let U := C ⊓ D
  let π : FreeGroup E →* (FreeGroup E ⧸ U) := QuotientGroup.mk' U
  let _ : Fintype (FreeGroup E ⧸ U) := Fintype.ofFinite _
  have onto := QuotientGroup.mk'_surjective U
  have below := QuotientGroup.ker_mk' U
  have safe := clean π.ker (below.trans_le inf_le_left)
  let _ := twice_elevations π (fun i => eval (w i)) (apart π.ker (below.trans_le inf_le_right))
  obtain ⟨B,finB,basis,rank⟩ := normal_cover_free_basis (MulEquiv.refl (FreeGroup E)) π onto
  let _ := finB
  have wide : 1 < Nat.card B := by
    have wideE : 1 < Nat.card E := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    have posQ : 0 < Fintype.card (FreeGroup E ⧸ U) := Fintype.card_pos
    have pos : (0 : ℤ) < (Fintype.card (FreeGroup E ⧸ U) : ℤ) * ((Nat.card E : ℤ) - 1) :=
      mul_pos (by exact_mod_cast posQ) (by omega)
    omega
  let _ : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp wide
  exact Cover.improvement_of_single_deletions _ π onto basis rank
    (deletion_unsplit w min live π onto safe basis)

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.improvement_of_rigid_marking
