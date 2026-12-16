import WNPlaneAbelian
import NilpotentCenterReduction

/-! Plane-free finitely generated virtually nilpotent groups are virtually
cyclic. The nullity of a power in the central quotient is proved from the
two independent integer coordinates, without a torsion-free assumption. -/
namespace WNPlane
open WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)
open TreeAdjoiningLanguages.NilpotentCenterReduction (Nilpotent All)

attribute [local instance] projectInstance

theorem nilpotent_tower (X : Type) [Group X] [Group.IsNilpotent X] : Nilpotent X := by
  apply Group.nilpotent_center_quotient_ind (P := fun A _ _ => @Nilpotent A (projectLaw A)) X
  · intro A _ _; exact .trivial (fun x => Subsingleton.elim _ _)
  · intro A _ _ ih
    let q := QuotientGroup.mk' (Subgroup.center A)
    let hom : MullerSchupp.CenterGeometry.Hom A (A ⧸ Subgroup.center A) := ⟨q,q.map_one,q.map_mul⟩
    apply Nilpotent.extend hom (QuotientGroup.mk'_surjective _) _ ih
    intro a ha x
    exact (Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff a).mp ha) x).symm

private theorem project_fg (X : Type) [Group X] [Group.FG X] :
    MullerSchupp.PathGrowth.FinitelyGenerated (All X).mem := by
  classical
  obtain ⟨ss,hs⟩ := Group.fg_def.mp ‹Group.FG X›
  refine ⟨ss.toList,fun x => ⟨fun _ => ?_,fun _ => trivial⟩⟩
  have hm : x ∈ Subgroup.closure (ss : Set X) := hs ▸ Subgroup.mem_top x
  induction hm using Subgroup.closure_induction with
  | mem x hx => exact .gen (by simpa using hx)
  | one => exact .unit
  | mul _ _ _ _ a b => exact .mult (a trivial) (b trivial)
  | inv _ _ a => exact .inv (a trivial)

private theorem nat_powers {X : Type} [Group X] (x : X) (n : ℕ) : MullerSchupp.ParentCosets.pow x n = x^n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => change MullerSchupp.ParentCosets.pow x n * x = _; rw [ih,pow_succ]

theorem center_axis_or_finite (X : Type) [Group X] [Group.FG X] [Group.IsNilpotent X] :
    Finite X ∨ ∃ z : X, Function.Injective (fun i : ℤ => z^i) ∧ ∀ x, Commute z x := by
  rcases TreeAdjoiningLanguages.NilpotentCenterReduction.center_or_finite (nilpotent_tower X) (project_fg X)
    with ⟨xs,hxs⟩ | ⟨z,inf,cent⟩
  · exact Or.inl (finite_of_list xs (fun _ => hxs _ trivial))
  · refine Or.inr ⟨z,injective_zpow_iff_not_isOfFinOrder.mpr ?_,cent⟩
    intro tors
    obtain ⟨n,hn,unit⟩ := isOfFinOrder_iff_pow_eq_one.mp tors
    exact inf n hn ((nat_powers z n).trans unit)

/-- Independent central and quotient directions give an embedded lattice. -/
theorem plane_of_axis_and_projection {X Y : Type} [Group X] [Group Y] (π : X→*Y)
    (z x : X) (hz : Function.Injective (fun a : ℤ => z^a))
    (comm : Commute z x) (kill : π z=1)
    (hx : Function.Injective (fun a : ℤ => (π x)^a)) : Nonempty (PlaneEmbedding X) := by
  let f (v : ℤ×ℤ) := z^v.1 * x^v.2
  refine ⟨⟨f,?_,by simp [f]; rfl,?_⟩⟩
  · intro a b h
    have h' := congrArg π h
    change π (z^a.1 * x^a.2)=π (z^b.1 * x^b.2) at h'
    simp only [map_mul,map_zpow,kill,one_zpow,one_mul] at h'
    have right := hx h'
    change z^a.1 * x^a.2 = z^b.1 * x^b.2 at h
    rw [right] at h
    exact Prod.ext (hz (mul_right_cancel h)) right
  · intro a b
    change z^(a.1+b.1) * x^(a.2+b.2) = (z^a.1 * x^a.2) * (z^b.1 * x^b.2)
    rw [zpow_add,zpow_add]
    exact ((comm.zpow_zpow b.1 a.2).mul_mul_mul_comm _ _)

theorem nilpotent_vc_of_no_plane (X : Type) [Group X] [Group.FG X] [Group.IsNilpotent X]
    (no : ¬ Nonempty (PlaneEmbedding X)) : Group.IsVirtuallyCyclic X := by
  rcases center_axis_or_finite X with finite | ⟨z,hz,comm⟩
  · infer_instance
  · let N := Subgroup.zpowers z
    let _ : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr
      (Subgroup.mem_center_iff.mpr (fun x => (comm x).symm)))
    let π := QuotientGroup.mk' N
    have kill : π z=1 := (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers _)
    rcases center_axis_or_finite (X ⧸ N) with finite | ⟨b,hb,_⟩
    · exact ⟨N,Subgroup.isCyclic_zpowers z,N.finiteIndex_iff_finite_quotient.mpr finite⟩
    · obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N b
      have h : Function.Injective (fun i : ℤ => (π x)^i) := by change π x=b at hx; rwa [hx]
      exact False.elim (no (plane_of_axis_and_projection π z x hz (comm x) kill h))

theorem virtually_nilpotent_vc_of_no_plane (X : Type) [Group X] [Group.FG X]
    (vn : Group.IsVirtuallyNilpotent X) (no : ¬ Nonempty (PlaneEmbedding X)) :
    Group.IsVirtuallyCyclic X := by
  obtain ⟨H,hn,hi⟩ := vn
  have inside : ¬ Nonempty (PlaneEmbedding H) := by
    rintro ⟨p⟩
    exact no ⟨⟨fun z => (p.toFun z : X),Subtype.val_injective.comp p.injective,
      congrArg Subtype.val p.zero,fun u v => congrArg Subtype.val (p.add u v)⟩⟩
  let _ : Group.IsVirtuallyCyclic H := nilpotent_vc_of_no_plane H inside
  exact vc_of_finite_index H

theorem virtually_nilpotent_iff {X T : Type} [Group X] (vn : Group.IsVirtuallyNilpotent X)
    {ev : T→X} (m : Marking ev) :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ IsVirtuallyFree X := by
  constructor
  · intro wn
    let _ : Group.FG X := fg_of_marking m
    let _ : Group.IsVirtuallyCyclic X := virtually_nilpotent_vc_of_no_plane X vn (no_plane m wn)
    exact virtually_free_of_vc X
  · exact WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m

theorem virtually_nilpotent_iff_vc {X T : Type} [Group X] (vn : Group.IsVirtuallyNilpotent X)
    {ev : T→X} (m : Marking ev) :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ Group.IsVirtuallyCyclic X := by
  constructor
  · intro wn
    let _ : Group.FG X := fg_of_marking m
    exact virtually_nilpotent_vc_of_no_plane X vn (no_plane m wn)
  · intro h; exact WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m (virtually_free_of_vc X)

#print axioms virtually_nilpotent_iff
end WNPlane
