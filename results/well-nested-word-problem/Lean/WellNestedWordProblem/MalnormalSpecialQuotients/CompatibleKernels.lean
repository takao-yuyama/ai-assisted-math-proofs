import WellNestedWordProblem.CubicalGeometry.FillingAuxiliaryIntersections

/-! The restriction of a sufficiently long compatible filling to an
arbitrary quasiconvex subgroup is its induced peripheral filling.
The depth is chosen before the filling and works for a whole
finite family of auxiliary subgroups simultaneously. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {m : Marking ev} {P : I→Subgroup G} {H:J→Subgroup G}

def inducedRelations (P:I→Subgroup G) (N:(i:I)→Subgroup (P i)) (L:Subgroup G) : Set L :=
  {a | ∃(i:I) (x:G),Infinite (P i⊓L.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) ∧
    ∃n:P i,n∈N i ∧ a.val=x*n.val*x⁻¹}

theorem compatible_kernel_depth [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i) :
    ∃d : Nat,∀{N : (i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      (∀j,Compatible P N (H j)) → ∀j,(Subgroup.normalClosure (relations P N)).comap (H j).subtype=
        Subgroup.normalClosure (inducedRelations P N (H j)) := by
  obtain ⟨B,spell⟩ := incident_spellings C Q S hyp qc qh am
  let M := shortcutMarking m P B
  obtain ⟨δ,q,hyper,convex⟩ := shortcut_geometry C Q B hyp qc
  obtain ⟨D,lift_⟩ := triangle_constraints δ q hyper convex am
  refine ⟨max 1 B*D,?_⟩
  intro N normal deep compatible
  let R := Subgroup.normalClosure (relations P N)
  let π := QuotientGroup.mk' R
  let K (j:J) := Subgroup.normalClosure (inducedRelations P N (H j))
  have kills (i) (n:P i) (h:n∈N i) : π n.val=1 :=
    (QuotientGroup.eq_one_iff n.val).mpr (Subgroup.subset_normalClosure ⟨i,⟨n,h⟩,rfl⟩)
  have prep (j:J) (b:H j) : CanPrepare M N (specified π K j b) := by
    intro z hz
    have hz' := hz
    obtain ⟨a,ha,_,_⟩ := hz'
    obtain ⟨w,eq,line,inc⟩ := spell j a
    have val := eq.trans ha
    refine ⟨w,val,variable_factor π j b w line (val ▸ hz) inc kills ?_⟩
    intro i x live n mem
    exact ⟨⟨_,compatible j i x live n mem⟩,Subgroup.subset_normalClosure ⟨i,x,live,n,mem,rfl⟩,rfl⟩
  intro j
  apply le_antisymm
  · intro h hh
    have zero : h.val*1*1 ∈ R := by simpa using (show h.val∈R from hh)
    obtain ⟨_,⟨u,rfl,hu,_⟩,_,⟨v,rfl,hv,_⟩,_,⟨w,rfl,hw,_⟩,eq⟩ :=
      lift_ normal (shortcut_deep B deep) _ _ _ (prep j h) (prep j 1) (prep j 1)
        h.val (specified_start π K j h) 1 (specified_start π K j 1) 1 (specified_start π K j 1) zero
    have one : u*(v*w)=1 := Subtype.ext (by simpa [mul_assoc] using eq)
    have umem : u∈K j := (eq_inv_of_mul_eq_one_left one) ▸ (K j).inv_mem ((K j).mul_mem (by simpa using hv) (by simpa using hw))
    have final := (K j).mul_mem ((K j).inv_mem hu) umem
    simpa [mul_assoc] using final
  · apply Subgroup.normalClosure_le_normal
    rintro a ⟨i,x,_,n,hn,eq⟩
    change a.val∈R
    rw [eq]
    exact (inferInstance:R.Normal).conj_mem _ (Subgroup.subset_normalClosure ⟨i,⟨n,hn⟩,rfl⟩) x

#print axioms compatible_kernel_depth
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

