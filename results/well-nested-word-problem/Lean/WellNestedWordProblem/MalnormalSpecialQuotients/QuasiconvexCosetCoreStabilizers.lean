import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCosetVisibility
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitIntersection
import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleMarkedOrbitBanks

/-! The visible pieces of a subgroup core are controlled by
intersections with conjugates of the original subgroup. These
intersection stabilizers are quasiconvex in the marked vertex
groups, so the local special model can be used for separation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T→G}

theorem subgroup_intersection_quasiconvex (m : Marking ev) (H P : Subgroup G)
    (R S : ℕ) (left : IsQuasiconvex m H R) (right : IsQuasiconvex m P S) :
    ∃ B,IsQuasiconvex m (H⊓P : Subgroup G) B := by
  classical
  let _ := WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.groupPointAction G
  let D := wordDistance m
  have iso (g x y : G) : D.d (g • x) (g • y)=D.d x y :=
    MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  have proper (n : ℕ) : {g : G | D.d 1 (g • 1)≤n}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m 1 n).toFinset.finite_toSet.subset
    intro g hg
    apply List.mem_toFinset.mpr
    apply MullerSchupp.Treewidth.contains_ball
    change D.d 1 (g*1)≤n at hg
    rwa [mul_one] at hg
  obtain ⟨B,near⟩ := intersection_cocompact (D:=D) (1 : G) iso proper H P R S
  refine ⟨B,?_⟩
  intro a h₁ h₂ i valid
  obtain ⟨x,hx,dx⟩ := left a h₁.1 h₂.1 i valid
  obtain ⟨y,hy,dy⟩ := right a h₁.2 h₂.2 i valid
  have sides : a.v i∈orbitNear (D:=D) (1 : G) H R∩orbitNear (D:=D) (1 : G) P S := by
    exact ⟨⟨⟨x,hx⟩,by change D.d (a.v i) (x*1)≤R; rwa [mul_one]⟩,
      ⟨⟨y,hy⟩,by change D.d (a.v i) (y*1)≤S; rwa [mul_one]⟩⟩
  obtain ⟨g,hg,hp,close⟩ := near _ sides
  refine ⟨g⁻¹,⟨H.inv_mem hg,P.inv_mem hp⟩,?_⟩
  have same := iso g⁻¹ (1 : G) (g • a.v i)
  rw [inv_smul_smul] at same
  change D.d (g⁻¹*1) (a.v i)=D.d 1 (g • a.v i) at same
  rw [mul_one,D.symm] at same
  exact same.trans_le close

theorem mapped_coset_piece_stabilizer (A H : Subgroup G) (g : G) :
    (MulAction.stabilizer A (QuotientGroup.mk g : G⧸H)).map A.subtype=
      A⊓H.map (MulAut.conj g).toMonoidHom := by
  have fixed (a : A) : a.val • (QuotientGroup.mk g : G⧸H)=QuotientGroup.mk g ↔
      g⁻¹*a.val*g∈H := by
    change (QuotientGroup.mk (a.val*g) : G⧸H)=QuotientGroup.mk g ↔ _
    rw [eq_comm,QuotientGroup.eq,mul_assoc]
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    apply And.intro a.property
    have take := (fixed a).mp ha
    refine ⟨g⁻¹*a.val*g,take,?_⟩
    change MulAut.conj g (g⁻¹*a.val*g)=a.val
    rw [MulAut.conj_apply]
    group
  · rintro ⟨inA,y,hy,rfl⟩
    refine ⟨⟨_,inA⟩,(fixed ⟨_,inA⟩).mpr ?_,rfl⟩
    change g⁻¹*(MulAut.conj g y)*g∈H
    rw [MulAut.conj_apply]
    rwa [show g⁻¹*(g*y*g⁻¹)*g=y by group]

theorem marked_vertex_coset_piece_quasiconvex (m : Marking ev) (C R S : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (H : Subgroup G) (qc : IsQuasiconvex m H R)
    (i : Orbit G V) (n : WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.OrbitMarking m i)
    (atVertex : IsQuasiconvex m (MulAction.stabilizer G i.out) S) (c : G⧸H) :
    ∃ B,SetConvex (wordDistance n.marking)
      (MulAction.stabilizer (MulAction.stabilizer G i.out) c : Set (MulAction.stabilizer G i.out)) B := by
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective c
  let A := MulAction.stabilizer G i.out
  apply (n.quasiconvex_transfer _).mpr
  have eq : A.subtype '' (MulAction.stabilizer A (QuotientGroup.mk g : G⧸H) : Set A)=
      ((MulAction.stabilizer A (QuotientGroup.mk g : G⧸H)).map A.subtype : Set G) := rfl
  rw [eq,mapped_coset_piece_stabilizer]
  obtain ⟨J,near⟩ := conjugate_convex m C hyp H g qc
  exact subgroup_intersection_quasiconvex m A _ S J atVertex near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.marked_vertex_coset_piece_quasiconvex
