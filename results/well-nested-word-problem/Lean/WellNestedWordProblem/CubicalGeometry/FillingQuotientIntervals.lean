import WellNestedWordProblem.CubicalGeometry.FillingSegmentFactors
import WellNestedWordProblem.CubicalGeometry.FillingTriangleConstraints
import WellNestedWordProblem.CubicalGeometry.QuasiconvexElectricIntervals

/-! Quotient geodesic intervals with endpoints in a quasiconvex
subgroup lift through a chosen intermediate quotient vertex. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G} {H : J→Subgroup G}

theorem quotient_intervals [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃d : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      ∀(π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
      (∀i j x,Infinite (P i⊓(H j).map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
        ∀h : P i,h∈N i → x*h.val*x⁻¹∈H j) →
      ∀(v : Marking (Subtype.val : generators m P π→A)) j (a b : A),a*b∈(H j).map π →
        v.norm.len a+v.norm.len b=v.norm.len (a*b) →
        ∃x y : G,π x=a ∧ π y=b ∧ x*y∈H j ∧
          cutLength m P x+cutLength m P y=cutLength m P (x*y) := by
  obtain ⟨B,spell⟩ := incident_spellings C Q S hyp qc qh am
  let M := shortcutMarking m P B
  obtain ⟨δ,q,hyper,convex⟩ := shortcut_geometry C Q B hyp qc
  obtain ⟨D,lift_⟩ := triangle_constraints δ q hyper convex am
  refine ⟨max 1 B*D,?_⟩
  intro A _ N normal deep π ker good v j a b image geod
  have kills (i) (n : P i) (h : n∈N i) : π n.val=1 := by
    apply MonoidHom.mem_ker.mp
    rw [ker]
    exact Subgroup.subset_normalClosure ⟨i,⟨n,h⟩,rfl⟩
  have cell : CanPrepare M N (H j : Set G) := by
    intro z hz
    let g : H j := ⟨z,hz⟩
    obtain ⟨w,eq,straight,inc⟩ := spell j g
    have stronger := variable_factor (K:=fun t => (⊤ : Subgroup (H t))) π j g w straight
      (eq ▸ specified_start π (fun t => (⊤ : Subgroup (H t))) j g) inc kills (by
        intro i x large n mem
        exact ⟨⟨_,good i j x large n mem⟩,trivial,rfl⟩)
    refine ⟨w,eq,eq ▸ hz,stronger.2.1,?_⟩
    intro l r i h k pat dk
    obtain ⟨u,val,_,_⟩ := stronger.2.2 l r i h k pat dk
    exact val ▸ u.property
  let X := segmentSet M P π a (v.norm.len a)
  let Y := segmentSet M P π b (v.norm.len b)
  have same (x : G) : cutLength M P x=cutLength m P x := shortcut_electric m P B _ _
  have get (t : A) : ∃x : G,x∈segmentSet M P π t (v.norm.len t) := by
    obtain ⟨x,eq,cap⟩ := tight_preimage m P π v t
    exact ⟨x,eq,(same x).le.trans cap.le⟩
  obtain ⟨x,hx⟩ := get a
  obtain ⟨y,hy⟩ := get b
  obtain ⟨z,hz,rep⟩ := ((H j).map π).inv_mem image
  have killed : x*y*z∈Subgroup.normalClosure (relations P N) := by
    rw [←ker,MonoidHom.mem_ker,map_mul,map_mul,hx.1,hy.1,rep,mul_inv_cancel]
  obtain ⟨x,mx,y,my,z,mz,closed⟩ := lift_ normal (shortcut_deep B deep) X Y (H j : Set G)
    (segment_factor M P π kills a _) (segment_factor M P π kills b _) cell x hx y hy z hz killed
  have inc : x*y∈H j := eq_inv_of_mul_eq_one_left closed ▸ (H j).inv_mem mz
  have bound := image_contract m P π v 1 (x*y)
  change v.norm.len ((π 1)⁻¹*π (x*y))≤cutLength m P (x*y) at bound
  rw [map_one,inv_one,one_mul,map_mul,mx.1,my.1,←geod] at bound
  have xa := (same x).symm.le.trans mx.2
  have yb := (same y).symm.le.trans my.2
  have tri := (electricDistance m P).triangle 1 x (x*y)
  have dist : (electricDistance m P).d x (x*y)=cutLength m P y := by simpa [cutLength] using electric_translate m P x 1 y
  rw [dist] at tri
  exact ⟨x,y,mx.1,my.1,inc,Nat.le_antisymm ((Nat.add_le_add xa yb).trans bound) tri⟩

#print axioms quotient_intervals
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
