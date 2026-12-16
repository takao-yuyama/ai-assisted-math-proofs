import WellNestedWordProblem.CubicalGeometry.FillingImageQuasiconvex
import WellNestedWordProblem.CubicalGeometry.FillingOrdinaryImage
import WellNestedWordProblem.CubicalGeometry.ElectricPhaseVertices

/-! The images of the original quasiconvex subgroups are uniformly
quasiconvex on relative geodesics, with proximity measured in the
image of the original finite alphabet, uniformly in the filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {m : Marking ev} {P : I→Subgroup G} {H:J→Subgroup G}

theorem straight_through (m : Marking ev) (P : I→Subgroup G) (x y : G)
    (eq : cutLength m P x+cutLength m P y=cutLength m P (x*y)) :
    ∃a : TaggedArc m P,a.path.first=1 ∧ a.path.last=x*y ∧ ∃i≤a.path.n,a.path.v i=x := by
  obtain ⟨u,hu,su⟩ := electric_word m P x
  obtain ⟨w,hw,sw⟩ := electric_word m P y
  have line : Straight m (u++w) := by
    refine ⟨fun e h => (List.mem_append.mp h).elim (su.1 e) (sw.1 e),?_⟩
    rw [read_append,hu,hw,←eq,List.length_append,←hu,←hw,su.2,sw.2]
  exact ⟨spelled 1 (u++w) line,by simp,by simp [hu,hw],u.length,by change u.length≤(u++w).length; simp,
    by change 1*read ((u++w).take u.length)=x; simp [hu]⟩

def PhaseConvex {X : Type} (D O : Distance X) (U : Set X) (R : Nat) : Prop :=
  ∀a : Arc D,a.first∈U → a.last∈U → ∀i≤a.n,∃z∈U,O.d (a.v i) z≤R

theorem projected_phase_convex [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d R : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
    ∀(π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
      (∀i j x,Infinite (P i⊓(H j).map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
        ∀h : P i,h∈N i → x*h.val*x⁻¹∈H j) →
    ∀(v : Marking (Subtype.val : generators m P π→A)) (o : Marking (fun t => π (ev t))) j,
      PhaseConvex (wordDistance v) (wordDistance o) ((H j).map π : Set A) R := by
  obtain ⟨d,lift_⟩ := quotient_intervals C Q S hyp qc qh am
  obtain ⟨R,near⟩ := phase_vertices_near C Q S hyp qc am
  refine ⟨d,R,?_⟩
  intro A _ N normal deep π ker good v o j a fs ls k hk
  let s := a.first⁻¹*a.v k
  let t := (a.v k)⁻¹*a.last
  have st : s*t=a.first⁻¹*a.last := by simp [s,t,mul_assoc]
  have gd : v.norm.len s+v.norm.len t=v.norm.len (s*t) := by
    rw [st]
    change (wordDistance v).d a.first (a.v k)+(wordDistance v).d (a.v k) a.last=(wordDistance v).d a.first a.last
    rw [a.from_first k hk,a.to_last k hk,a.endpoints]
    omega
  have mem : s*t∈(H j).map π := st ▸ ((H j).map π).mul_mem (((H j).map π).inv_mem fs) ls
  obtain ⟨x,y,ex,_,xy,line⟩ := lift_ normal deep π ker good v j s t mem gd
  obtain ⟨b,b0,b1,i,hi,at_⟩ := straight_through m P x y line
  obtain ⟨z,hz,dist⟩ := near (H j : Set G) (qh j) b (by rw [b0]; exact (H j).one_mem) (by rwa [b1]) i hi
  refine ⟨a.first*π z,((H j).map π).mul_mem fs ⟨z,hz,rfl⟩,?_⟩
  have seg : a.first*π x=a.v k := by rw [ex]; simp [s]
  have small := (ordinary_contract m π o x z).trans (at_ ▸ dist)
  rw [←seg]
  exact (MullerSchupp.CenterGeometry.dist_translate o.norm a.first (π x) (π z)).le.trans small

#print axioms projected_phase_convex
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
