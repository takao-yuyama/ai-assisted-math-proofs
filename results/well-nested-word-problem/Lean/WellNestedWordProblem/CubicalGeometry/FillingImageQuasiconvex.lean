import WellNestedWordProblem.CubicalGeometry.FillingQuotientIntervals

/-! A uniform quasiconvexity constant for all original cell-group
images in the finite projected relative marking of the filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G} {H : J→Subgroup G}

theorem image_quasiconvex [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃d R : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      ∀(π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
      (∀i j x,Infinite (P i⊓(H j).map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
        ∀h : P i,h∈N i → x*h.val*x⁻¹∈H j) →
      ∀(v : Marking (Subtype.val : generators m P π→A)) j,IsQuasiconvex v ((H j).map π) R := by
  obtain ⟨d,lifting⟩ := quotient_intervals C Q S hyp qc qh am
  obtain ⟨R,near⟩ := quasiconvex_electric_intervals C Q S hyp qc
  refine ⟨d,R,?_⟩
  intro A _ N normal deep π ker good v j a first last k hk
  let s := a.first⁻¹*a.v k
  let t := (a.v k)⁻¹*a.last
  have st : s*t=a.first⁻¹*a.last := by simp [s,t,mul_assoc]
  have geod : v.norm.len s+v.norm.len t=v.norm.len (s*t) := by
    rw [st]
    change (wordDistance v).d a.first (a.v k)+(wordDistance v).d (a.v k) a.last=(wordDistance v).d a.first a.last
    rw [a.from_first k hk,a.to_last k hk,a.endpoints]
    omega
  have member : s*t∈(H j).map π := st ▸ ((H j).map π).mul_mem (((H j).map π).inv_mem first) last
  obtain ⟨x,y,xs,yt,xy,straight⟩ := lifting normal deep π ker good v j s t member geod
  have eq : (electricDistance m P).d x (x*y)=cutLength m P y := by simpa [cutLength] using electric_translate m P x 1 y
  obtain ⟨z,hz,close⟩ := near (H j : Set G) (qh j) 1 (H j).one_mem (x*y) xy x (by rw [eq]; exact straight)
  refine ⟨a.first*π z,((H j).map π).mul_mem first ⟨z,hz,rfl⟩,?_⟩
  have short := (image_contract m P π v x z).trans close
  have seg : a.first*π x=a.v k := by rw [xs]; simp [s]
  rw [←seg]
  exact (MullerSchupp.CenterGeometry.dist_translate v.norm a.first (π x) (π z)).le.trans short

#print axioms image_quasiconvex
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
