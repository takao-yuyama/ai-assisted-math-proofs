import WellNestedWordProblem.CubicalGeometry.FillingConstraintProducts
import Mathlib.Data.List.Forall2

namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

inductive TriangleSlot | first | second | third

def triangleSets (X Y Z : Set G) : TriangleSlot → Set G
  | .first => X
  | .second => Y
  | .third => Z

def CanPrepare (m : Marking ev) (N : (i:I)→Subgroup (P i)) (U : Set G) : Prop :=
  ∀g∈U,∃w : List (Letter P),read w=g ∧ PreparedFactor m N U 1 w

theorem triangle_constraints [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d : Nat,∀{N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      ∀X Y Z : Set G,CanPrepare m N X → CanPrepare m N Y → CanPrepare m N Z →
      ∀x∈X,∀y∈Y,∀z∈Z,x*y*z∈Subgroup.normalClosure (relations P N) →
      ∃a∈X,∃b∈Y,∃c∈Z,a*b*c=1 := by
  obtain ⟨D,lift_⟩ := constraint_products (A:=TriangleSlot) C Q hyp qc am
  refine ⟨D*(6+3),?_⟩
  intro N normal depth X Y Z px py pz x hx y hy z hz killed
  let s : List TriangleSlot := [.first,.second,.third]
  have prep (a : TriangleSlot) : CanPrepare m N (triangleSets X Y Z a) := by cases a <;> assumption
  obtain ⟨v,ok,eq⟩ := lift_ 3 normal depth (triangleSets X Y Z) (fun _ => 1) prep s (by decide) [x,y,z]
    (.cons hx (.cons hy (.cons hz .nil))) (by simpa [mul_assoc] using killed)
  obtain ⟨a,v1,ha,p1,rfl⟩ := List.forall₂_cons_left_iff.mp ok
  obtain ⟨b,v2,hb,p2,rfl⟩ := List.forall₂_cons_left_iff.mp p1
  obtain ⟨c,v3,hc,p3,rfl⟩ := List.forall₂_cons_left_iff.mp p2
  obtain rfl : v3=[] := List.forall₂_nil_left_iff.mp p3
  exact ⟨a,ha,b,hb,c,hc,by simpa [mul_assoc] using eq⟩

#print axioms triangle_constraints
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
