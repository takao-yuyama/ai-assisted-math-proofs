import WellNestedWordProblem.CubicalGeometry.FillingCompatibleConfigurations
import WellNestedWordProblem.CubicalGeometry.FillingProjectedCosets

/-! Simultaneous equality of the images of pointwise stabilizers
for every subconfiguration of a fixed finite set of labelled
cosets. The depth is chosen before the filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {m : Marking ev} {P : I→Subgroup G} {H:J→Subgroup G}

theorem configuration_depth [Fintype I] [DecidableEq (Coset H)] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,∃S,IsQuasiconvex m (H j) S)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i)
    (pool : Finset (Coset H)) :
    ∃d : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
    ∀(π : G→*A),Function.Surjective π → π.ker=Subgroup.normalClosure (relations P N) →
      (∀j,Compatible P N (H j)) → ∀[DecidableEq (Coset (fun i => (H i).map π))] (s : Finset (Coset H)),s⊆pool →
      (pointwise G s).map π=pointwise A (s.image (projectCoset H π)) := by
  classical
  let J' := {s // s∈pool.powerset}
  let U (s : J') := pointwise G s.val
  have cq (s : J') : ∃R,IsQuasiconvex m (U s) R := pointwise_convex m C hyp H qh s.val
  choose r convex using cq
  let S := Finset.univ.sup r
  have uniform (s : J') : IsQuasiconvex m (U s) S := by
    intro a st en i hi
    obtain ⟨h,hh,close⟩ := convex s a st en i hi
    exact ⟨h,hh,close.trans (Finset.le_sup (f:=r) (Finset.mem_univ s))⟩
  obtain ⟨d,cap⟩ := intersection_depth C Q S hyp qc uniform am
  refine ⟨d,?_⟩
  intro A _ N normal deep π onto ker good _ s sub
  have aux (s : J') : Compatible P N (U s) := Compatible.configuration H good s.val
  have meet (a b : Finset (Coset H)) (ha : a⊆pool) (hb : b⊆pool) :
      (pointwise G a⊓pointwise G b).map π=(pointwise G a).map π⊓(pointwise G b).map π :=
    cap normal deep π ker aux ⟨a,Finset.mem_powerset.mpr ha⟩ ⟨b,Finset.mem_powerset.mpr hb⟩
  induction s using Finset.induction_on with
  | empty =>
    ext z
    constructor
    · intro _; simp [mem_fixingSubgroup_iff]
    · intro _
      obtain ⟨x,rfl⟩ := onto z
      exact ⟨x,(mem_fixingSubgroup_iff G).mpr (by simp),rfl⟩
  | insert x s fresh ih =>
    have hx : x∈pool := sub (Finset.mem_insert_self ..)
    have hs : s⊆pool := (Finset.subset_insert ..).trans sub
    rw [pointwise_insert,meet _ _ (Finset.singleton_subset_iff.mpr hx) hs,project_singleton,ih hs,Finset.image_insert,pointwise_insert]

#print axioms configuration_depth
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
