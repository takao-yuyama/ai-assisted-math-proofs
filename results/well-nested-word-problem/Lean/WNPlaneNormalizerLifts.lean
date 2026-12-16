import WNPlaneFreeActionLifts
import WNPlaneFiniteTransporters
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! The free subgroup in the normalizer has the same action image
as the original finitely generated group and meets the locally finite
subgroup trivially. This is the input to the four-block grammar code. -/
namespace WNPlane.FreeLift
open WellNestedWordProblem.NormalizerReduction VirtualCentralizer
open MullerSchupp.ParentCosets (InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G]

theorem local_periodic (K:Subgroup G) (loc:∀J:Subgroup G,J≤K→J.FG→Finite J) {g:G} (hg:g∈K) : IsOfFinOrder g := by
  let J := Subgroup.closure ({g}:Set G)
  have sub : J≤K := (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hg)
  have fg : J.FG := ⟨{g},by simp [J]⟩
  have _ := loc J sub fg
  let a : J := ⟨g,Subgroup.subset_closure (Set.mem_singleton _)⟩
  obtain ⟨n,pos,eq⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩

theorem periodic_action {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (H K:Subgroup G) (norm:H≤Subgroup.normalizer (K:Set G)) (loc:∀J:Subgroup G,J≤K→J.FG→Finite J) (u:H) :
    IsOfFinOrder (action H K norm u) := by
  obtain ⟨n,pos,central⟩ := WellNestedWordProblem.ConjugateOrbits.action_power m wp K loc u.val (norm u.property)
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,pos,?_⟩
  rw [←map_pow]
  apply MulEquiv.ext
  intro t
  apply Subtype.ext
  change (u:G)^n*(t:G)*((u:G)^n)⁻¹=t
  rw [(central t.val t.property).eq,mul_inv_cancel_right]

structure Lifts (H K:Subgroup G) (norm:H≤Subgroup.normalizer (K:Set G)) where
  alphabet : Type
  [finite : Finite alphabet]
  morphism : FreeGroup alphabet→*H
  injective : Function.Injective (H.subtype.comp morphism)
  image : ((action H K norm).comp morphism).range=(action H K norm).range
  disjoint : ∀w:FreeGroup alphabet,(morphism w:G)∈K→w=1

attribute [instance] Lifts.finite

theorem normalizer_lifts (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (H K:Subgroup G) (fg:H.FG) (norm:H≤Subgroup.normalizer (K:Set G)) (loc:∀J:Subgroup G,J≤K→J.FG→Finite J) :
    Finite (action H K norm).range ∨ Nonempty (Lifts H K norm) := by
  classical
  let act := action H K norm
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr fg
  have periodic := periodic_action m wp H K norm loc
  by_cases small:Group.IsVirtuallyCyclic H
  · left
    let _ := Group.IsVirtuallyCyclic.of_surjective act.rangeRestrict act.rangeRestrict_surjective
    apply finite_vc_torsion act.range
    rintro ⟨_,u,rfl⟩
    obtain ⟨n,pos,eq⟩ := (periodic u).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext eq⟩
  obtain ⟨S,generate,fS⟩ := Group.fg_iff.mp (inferInstance:Group.FG H)
  let _ : Finite S := fS.to_subtype
  let orig:S→H := Subtype.val
  have orig_surj : Function.Surjective (FreeGroup.lift orig) := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    simpa [orig,Subtype.range_coe] using generate
  have large : ¬Group.IsVirtuallyCyclic H.subtype.range := by rw [Subgroup.range_subtype]; exact small
  obtain ⟨v,same,inj⟩ := free_lifts tf m wp H.subtype large act periodic orig
  let p := FreeGroup.lift v
  have action_eq : act.comp p=act.comp (FreeGroup.lift orig) := by
    ext1 i; simpa [p,FreeGroup.lift_apply_of] using same i
  have full : (act.comp p).range=act.range := by
    rw [action_eq]
    ext y
    constructor
    · rintro ⟨g,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨t,rfl⟩; obtain ⟨g,rfl⟩ := orig_surj t; exact ⟨g,rfl⟩
  refine Or.inr ⟨⟨S,p,inj,full,?_⟩⟩
  intro w hw
  obtain ⟨n,pos,eq⟩ := (local_periodic K loc hw).exists_pow_eq_one
  apply (isOfFinOrder_iff_eq_one w).mp
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n,pos,inj ?_⟩
  rw [map_pow,map_one]; exact eq


#print axioms normalizer_lifts
end WNPlane.FreeLift
