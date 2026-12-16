import WellNestedWordProblem.CubicalGeometry.FillingTriangleLifts
import WellNestedWordProblem.CubicalGeometry.FillingOrdinaryImage
import WellNestedWordProblem.CubicalGeometry.PhaseThinTriangles

/-! Quotient geodesic triangles in the projected relative alphabet
are phase thin in the projected original alphabet. The constant is
independent of all peripheral quotient sizes. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev:T→G} {m : Marking ev} {P : I→Subgroup G}

def PhaseThin {X : Type} (D O : Distance X) (R : Nat) : Prop :=
  ∀a b c : Arc D,a.first=b.first → a.last=c.first → b.last=c.last → ∀i≤a.n,
    (∃j≤b.n,O.d (a.v i) (b.v j)≤R) ∨ (∃j≤c.n,O.d (a.v i) (c.v j)≤R)

theorem projected_phase_thin [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d R : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
    ∀(π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
    ∀(v : Marking (Subtype.val : generators m P π→A)) (o : Marking (fun t => π (ev t))),
      PhaseThin (wordDistance v) (wordDistance o) R := by
  obtain ⟨d,lift_⟩ := triangle_lift C Q hyp qc am
  obtain ⟨R,thin⟩ := phase_triangles C Q hyp qc am
  refine ⟨d,R,?_⟩
  intro A _ N normal deep π kernel v o a b c root end1 end2 i hi
  obtain ⟨X,Y,Z,xy,yz,zx,cx,cy,cz⟩ := lift_ normal deep π kernel v a c b.rev end1 (by simpa using end2.symm) (by simpa using root.symm)
  let f (g:G) := a.first*π g
  have shrink (x y:G) : (wordDistance o).d (f x) (f y)≤(wordDistance m).d x y :=
    (MullerSchupp.CenterGeometry.dist_translate o.norm a.first (π x) (π y)).le.trans (ordinary_contract m π o x y)
  have iz : i≤X.path.n := cx.1 ▸ hi
  obtain ⟨z,pos,close⟩ := thin X Z.reverse Y (by simpa using zx.symm) xy (by simpa using yz.symm) i iz
  have bound := (shrink (X.path.v i) z).trans close
  change (wordDistance o).d (a.first*π (X.path.v i)) (f z)≤R at bound
  rw [show a.first*π (X.path.v i)=a.v i from cx.2 i hi] at bound
  rcases pos with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · change j≤Z.path.n at hj
    have eq : Z.path.n=b.n := cz.1
    have jb : j≤b.n := eq ▸ hj
    have point := cz.2 (Z.path.n-j) (by change Z.path.n-j≤b.n; omega)
    change f (Z.path.v (Z.path.n-j))=b.v (b.n-(Z.path.n-j)) at point
    change (wordDistance o).d (a.v i) (f (Z.path.v (Z.path.n-j)))≤R at bound
    rw [point,eq,Nat.sub_sub_self jb] at bound
    exact .inl ⟨j,jb,bound⟩
  · have jc : j≤c.n := cy.1 ▸ hj
    change (wordDistance o).d (a.v i) (a.first*π (Y.path.v j))≤R at bound
    rw [show a.first*π (Y.path.v j)=c.v j from cy.2 j jc] at bound
    exact .inr ⟨j,jc,bound⟩

#print axioms projected_phase_thin
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
