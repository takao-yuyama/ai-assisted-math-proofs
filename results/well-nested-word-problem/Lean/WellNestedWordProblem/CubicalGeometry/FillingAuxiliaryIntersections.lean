import WellNestedWordProblem.CubicalGeometry.FillingQuotientIntervals

/-! Uniform preservation of pairwise intersections for a finite
auxiliary family of quasiconvex subgroups satisfying the incidence
condition. This includes intersections of conjugates of the
prescribed cell groups. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {m : Marking ev} {P : I→Subgroup G} {H:J→Subgroup G}

def Compatible (P : I→Subgroup G) (N : (i:I)→Subgroup (P i)) (H : Subgroup G) : Prop :=
  ∀i x,Infinite (P i⊓H.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
    ∀h : P i,h∈N i → x*h.val*x⁻¹∈H

theorem intersection_depth [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d : Nat,∀{A : Type} [GroupLaw A] {N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
    ∀(π : G→*A),π.ker=Subgroup.normalClosure (relations P N) →
      (∀j,Compatible P N (H j)) → ∀i j,(H i⊓H j).map π=(H i).map π⊓(H j).map π := by
  obtain ⟨B,spell⟩ := incident_spellings C Q S hyp qc qh am
  let M := shortcutMarking m P B
  obtain ⟨δ,q,hyper,convex⟩ := shortcut_geometry C Q B hyp qc
  obtain ⟨D,lift_⟩ := triangle_constraints δ q hyper convex am
  refine ⟨max 1 B*D,?_⟩
  intro A _ N normal deep π ker good i j
  let K (j : J) : Subgroup (H j) := ⊤
  have kills (i) (n : P i) (h : n∈N i) : π n.val=1 := by
    apply MonoidHom.mem_ker.mp
    rw [ker]
    exact Subgroup.subset_normalClosure ⟨i,⟨n,h⟩,rfl⟩
  have prep (j : J) (b : H j) : CanPrepare M N (specified π K j b) := by
    intro z hz
    have hz2 := hz
    obtain ⟨a,ha,_,_⟩ := hz2
    obtain ⟨w,eq,line,inc⟩ := spell j a
    have val := eq.trans ha
    refine ⟨w,val,variable_factor π j b w line (val ▸ hz) inc kills ?_⟩
    intro t x large n mem
    exact ⟨⟨_,good j t x large n mem⟩,trivial,rfl⟩
  ext z
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨x,ha,rfl⟩,⟨x,hb,rfl⟩⟩
  · rintro ⟨⟨a,ha,ae⟩,⟨b,hb,be⟩⟩
    let x : H i := ⟨a,ha⟩
    let y : H j := ⟨b⁻¹,(H j).inv_mem hb⟩
    have null : a*1*b⁻¹∈Subgroup.normalClosure (relations P N) := by
      rw [←ker,MonoidHom.mem_ker,mul_one,map_mul,map_inv,ae,be,mul_inv_cancel]
    obtain ⟨l,⟨u,hu,_,pu⟩,s,⟨v,hv,_,pv⟩,r,⟨w,hw,_,_⟩,cl⟩ :=
      lift_ normal (shortcut_deep B deep) _ _ _ (prep i x) (prep i 1) (prep j y)
        a (specified_start π K i x) 1 (specified_start π K i 1) b⁻¹ (specified_start π K j y) null
    have first : l*s∈H i := (H i).mul_mem (hu ▸ u.property) (hv ▸ v.property)
    have last : l*s∈H j := (eq_inv_of_mul_eq_one_left cl) ▸ (H j).inv_mem (hw ▸ w.property)
    exact ⟨l*s,⟨first,last⟩,by rw [map_mul,pu,pv]; simpa [x] using ae⟩

#print axioms intersection_depth
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
