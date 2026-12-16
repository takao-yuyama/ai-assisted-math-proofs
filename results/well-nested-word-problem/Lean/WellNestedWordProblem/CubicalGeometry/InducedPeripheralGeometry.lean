import WellNestedWordProblem.CubicalGeometry.InducedKernelConstraints
import WNGeometryLocalQuasiconvexity

/-! Each induced peripheral is quasiconvex in the ambient group.
Its finite generation also implies quasiconvexity in every intrinsic
marking of an original virtually free subgroup. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)] {F:Family H} {i:I}

theorem peripheral_image (a:Incidence F i) :
    a.peripheral.map (H i).subtype=H i⊓(setwise G a.1.val).map (MulAut.conj a.repr⁻¹).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨h,hs,rfl⟩
    exact ⟨h.property,⟨_,hs,by simp [mul_assoc]⟩⟩
  · rintro ⟨hg,⟨z,hz,eq⟩⟩
    refine ⟨⟨g,hg⟩,?_,rfl⟩
    change a.repr*g*a.repr⁻¹∈setwise G a.1.val
    rw [←eq]; simpa [MulAut.conj_apply,mul_assoc] using hz

theorem ambient_quasiconvex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (a:Incidence F i) :
    ∃S,IsQuasiconvex m (a.peripheral.map (H i).subtype) S := by
  rw [peripheral_image]
  obtain ⟨Q,hq⟩ := qc i
  obtain ⟨R,cr⟩ := setwise_convex m C hyp H qc a.1.val
  obtain ⟨Z,cz⟩ := conjugate_convex m C hyp _ a.repr⁻¹ cr
  exact intersection m _ _ hq cz

theorem fg (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (a:Incidence F i) : a.peripheral.FG := by
  obtain ⟨Q,cv⟩ := ambient_quasiconvex m C hyp qc a
  let e := a.peripheral.equivMapOfInjective (H i).subtype (H i).subtype_injective
  let _ := (Group.fg_iff_subgroup_fg _).mpr (finite_generators m _ Q cv)
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f:=e.symm.toMonoidHom) e.symm.surjective)

theorem intrinsic_quasiconvex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (vf:FreeSub (H i)) (a:Incidence F i) :
    let _ : GroupLaw (H i) := WNPlane.projectLaw _
    ∀{B:Type} {e:B→H i} (v:Marking e),∃R,SetConvex (wordDistance v) (a.peripheral:Set (H i)) R := by
  let _ : GroupLaw (H i) := WNPlane.projectLaw _
  dsimp only
  intro B e v
  let S := H i
  let D := wordDistance v
  let conclusion (grp:Group S) : Prop := letI := grp; ∀K:Subgroup S,K.FG → ∃R,SetConvex D (K:Set S) R
  have work : conclusion (Electric.Combing.toGroup S) := by
    let _ := Electric.Combing.toGroup S
    intro K gen
    have all : IsQuasiconvex v (⊤:Subgroup S) 0 := fun b _ _ j _=>⟨b.v j,trivial,(D.refl _).le⟩
    have free : FreeSub (⊤:Subgroup S) := free_under_embedding (⊤:Subgroup S).subtype Subtype.coe_injective vf
    exact subgroup_quasiconvex v _ _ all free le_top gen
  have equal : Electric.Combing.toGroup S=(H i).toGroup := Group.ext rfl
  exact (congrArg conclusion equal).mp work _ (fg m C hyp qc a)

#print axioms intrinsic_quasiconvex
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence
