import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedHierarchyFilling
import WellNestedWordProblem.MalnormalSpecialQuotients.CoverAuxiliaryFullness
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualMalnormality
import WellNestedWordProblem.MalnormalSpecialQuotients.CoverPeripherals

/-! Applying height nonincrease inside a chosen normal cover
keeps each of its malnormal auxiliary groups almost malnormal. -/

namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup

variable {G A I : Type} [GroupLaw G] [Group A]

theorem peripheral_image_finite_of_filling
    (P : I → Subgroup G) (N : (i : I) → Subgroup (P i)) (π : G →* A)
    (kernel : π.ker = Subgroup.normalClosure (relations P N)) (i : I) [(N i).Normal] [(N i).FiniteIndex] :
    Finite ((π.comp (P i).subtype).range) := by
  let f := π.comp (P i).subtype
  have kill (h : P i) (hh : h ∈ N i) : f.rangeRestrict h = 1 := by
    apply Subtype.ext
    change h.val ∈ π.ker
    rw [kernel]
    exact Subgroup.subset_normalClosure ⟨i,⟨h,hh⟩,rfl⟩
  let q := QuotientGroup.lift (N i) f.rangeRestrict kill
  apply Finite.of_surjective q
  intro y
  obtain ⟨h,eq⟩ := f.rangeRestrict_surjective y
  exact ⟨QuotientGroup.mk h,eq⟩

end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.CubicalGeometry.Depth FillingWords WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WNPlane
open WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T I J : Type} [GroupLaw G] {ev : T → G}
variable (B : Subgroup G) [B.Normal] (P : I → Subgroup G)

theorem cover_peripheral_image (i : I) (q : G ⧸ B) :
    (peripheral B P i q).map B.subtype = B ⊓ (P i).map (MulAut.conj q.out⁻¹).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨b.property,q.out*b.val*q.out⁻¹,(mem_peripheral B P i q b).mp hb,?_⟩
    change q.out⁻¹*(q.out*b.val*q.out⁻¹)*(q.out⁻¹)⁻¹ = b.val
    group
  · rintro ⟨h,⟨n,hn,read⟩⟩
    let b : B := ⟨g,h⟩
    refine ⟨b,(mem_peripheral B P i q b).mpr ?_,rfl⟩
    have eq : q.out*b.val*q.out⁻¹ = n := by
      change q.out⁻¹*n*(q.out⁻¹)⁻¹ = g at read
      change q.out*g*q.out⁻¹ = n
      rw [←read]
      group
    exact eq.symm ▸ hn

omit [B.Normal] in
theorem restricted_subgroup_image (H : Subgroup G) :
    (H.subgroupOf B).map B.subtype = B ⊓ H := by
  ext g
  exact ⟨by rintro ⟨b,hb,rfl⟩; exact ⟨b.property,hb⟩,
    fun h => ⟨⟨g,h.1⟩,h.2,rfl⟩⟩

variable [B.FiniteIndex] [Fintype I] [Fintype J] (H : J → Subgroup G)

private theorem uniform_set_convex {K A : Type} [Fintype K] (D : Distance A)
    (sets : K → Set A) (bounds : ∀ i, ∃ Q : ℕ, SetConvex D (sets i) Q) :
    ∃ Q : ℕ, ∀ i, SetConvex D (sets i) Q := by
  classical
  choose q near using bounds
  refine ⟨Finset.univ.sup q,fun i a left right k hk => ?_⟩
  obtain ⟨x,hx,dist⟩ := near i a left right k hk
  exact ⟨x,hx,dist.trans (Finset.le_sup (f := q) (Finset.mem_univ i))⟩

set_option maxHeartbeats 1200000 in
theorem cover_auxiliary_marking (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, ∃ Q, IsQuasiconvex m (P i) Q) (qh : ∀ j, ∃ Q, IsQuasiconvex m (H j) Q) :
    letI := WNPlane.projectLaw B
    ∃ (U : Type) (gen : U → B) (n : Marking gen) (K Q S : ℕ), Rips.FourPoint (wordDistance n) K ∧
      (∀ j : Label B P, SetConvex (wordDistance n) (peripheral B P j.1 j.2.out : Set B) Q) ∧
      ∀ j, SetConvex (wordDistance n) ((H j).subgroupOf B : Set B) S := by
  let _ := WNPlane.projectLaw B
  let _ : Fintype (Label B P) := Fintype.ofFinite _
  obtain ⟨U,gen,n,K,hyper,pull⟩ := finite_index_marking m B C hyp
  obtain ⟨Q,qB⟩ := finite_index_quasiconvex m B
  obtain ⟨S,qP⟩ := uniform_set_convex (wordDistance n) (fun j : Label B P => (peripheral B P j.1 j.2.out : Set B)) (by
    intro j
    obtain ⟨R,old⟩ := qc j.1
    obtain ⟨r,lifted⟩ := WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp (P j.1) j.2.out.out⁻¹ old
    obtain ⟨b,bound⟩ := intersection m _ _ qB lifted
    exact pull _ b (show IsQuasiconvex m ((peripheral B P j.1 j.2.out).map B.subtype) b from
      (cover_peripheral_image B P j.1 j.2.out).symm ▸ bound))
  obtain ⟨Z,qH⟩ := uniform_set_convex (wordDistance n) (fun j => ((H j).subgroupOf B : Set B)) (by
    intro j
    obtain ⟨R,old⟩ := qh j
    obtain ⟨b,bound⟩ := intersection m _ _ qB old
    exact pull _ b (show IsQuasiconvex m (((H j).subgroupOf B).map B.subtype) b from
      (restricted_subgroup_image B (H j)).symm ▸ bound))
  exact ⟨U,gen,n,K,S,Z,hyper,qP,qH⟩

private def AuxiliaryAvoidance {B U K D : Type} [GroupLaw B] [Group B] {gen : U → B}
    (_ : Marking gen) (P : K → Subgroup B) (H : D → Subgroup B) : Prop :=
  ∃ T : (i : K) → FiniteIndexNormalSubgroup (P i),
    ∀ (N : (i : K) → Subgroup (P i)), (∀ i, (N i).Normal) → (∀ i, (N i).FiniteIndex) →
      (∀ i, N i ≤ (T i).toSubgroup) →
      ∀ {A : Type} [Group A] (π : B →* A), Function.Surjective π →
        π.ker = Subgroup.normalClosure (raw P N) →
        ∀ j (r : A), Infinite ((H j).map π ⊓ ((H j).map π).map (MulAut.conj r).toMonoidHom : Subgroup A) →
          r ∈ (H j).map π

set_option maxHeartbeats 1800000 in
private theorem auxiliary_avoidance_for_groups {B U K D : Type} [law : GroupLaw B] [grp : Group B]
    [Fintype K] [Fintype D] {gen : U → B}
    (group_eq : @Electric.Combing.toGroup B law = grp) (n : Marking gen) (C Q S : ℕ)
    (hyp : Rips.FourPoint (wordDistance n) C) (P : K → Subgroup B) (H : D → Subgroup B)
    (qc : ∀ i, SetConvex (wordDistance n) (P i : Set B) Q)
    (qh : ∀ j, SetConvex (wordDistance n) (H j : Set B) S)
    (am : ∀ i j (x : B), Infinite (P i ⊓ (P j).map (MulAut.conj x).toMonoidHom : Subgroup B) →
      i = j ∧ x ∈ P i)
    (full : ∀ j, TreeFilling.Full P (H j))
    (apart : ∀ j (x : B), Infinite (H j ⊓ (H j).map (MulAut.conj x).toMonoidHom : Subgroup B) → x ∈ H j)
    (covers : FiniteTorsionCovers B) : AuxiliaryAvoidance n P H := by
  let claim (engine : Group B) : Prop :=
    letI := engine
    ∀ (P : K → Subgroup B) (H : D → Subgroup B),
      (∀ i, SetConvex (wordDistance n) (P i : Set B) Q) →
      (∀ j, SetConvex (wordDistance n) (H j : Set B) S) →
      (∀ i j (x : B), Infinite (P i ⊓ (P j).map (MulAut.conj x).toMonoidHom : Subgroup B) →
        i = j ∧ x ∈ P i) →
      (∀ j, TreeFilling.Full P (H j)) →
      (∀ j (x : B), Infinite (H j ⊓ (H j).map (MulAut.conj x).toMonoidHom : Subgroup B) → x ∈ H j) →
      FiniteTorsionCovers B → AuxiliaryAvoidance n P H
  have native : claim (@Electric.Combing.toGroup B law) := by
    let _ : Group B := @Electric.Combing.toGroup B law
    dsimp only [claim]
    intro P H qc qh am full apart covers
    obtain ⟨d,stable⟩ := CubicalGeometry.Depth.FillingWords.individually_almost_malnormal_images (m := n) H C Q S hyp qc qh am apart
    have cover (i : K) : FiniteTorsionCovers (P i) :=
      FiniteTorsionCovers.pullback (P i).subtype (P i).subtype_injective covers
    obtain ⟨T,depth⟩ := DoubleDot.Stage.finite_threshold_of_depth n P d cover
    refine ⟨T,?_⟩
    intro N normal finite small A actual
    let law' : GroupLaw A := @WNPlane.projectLaw A actual
    let target (engine : Group A) : Prop :=
      letI := engine
      ∀ (π : B →* A), Function.Surjective π → π.ker = Subgroup.normalClosure (raw P N) →
        ∀ j (r : A), Infinite ((H j).map π ⊓ ((H j).map π).map (MulAut.conj r).toMonoidHom : Subgroup A) →
          r ∈ (H j).map π
    have aux : target (@Electric.Combing.toGroup A law') := by
      let _ := law'
      let _ : Group A := @Electric.Combing.toGroup A law'
      dsimp only [target]
      intro π onto kernel
      let _ (i : K) := normal i
      let _ (i : K) := finite i
      have near (j : D) : CubicalGeometry.Depth.FillingWords.Compatible P N (H j) :=
        fun i x live h _ => full j i x live h
      have finite_images (i : K) : Finite ((π.comp (P i).subtype).range) :=
        CubicalGeometry.Depth.FillingWords.peripheral_image_finite_of_filling P N π kernel i
      exact stable normal (depth small) π onto kernel finite_images near
    have equal_group : @Electric.Combing.toGroup A law' = actual := Group.ext rfl
    exact (congrArg target equal_group).mp aux
  exact (congrArg claim group_eq).mp native P H qc qh am full apart covers

set_option maxHeartbeats 1800000 in
theorem restricted_auxiliary_fillings (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, ∃ Q, IsQuasiconvex m (P i) Q) (qh : ∀ j, ∃ Q, IsQuasiconvex m (H j) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) →
      i = j ∧ r ∈ P i)
    (full : ∀ j, TreeFilling.Full P (H j)) (malnormal : ∀ j, Malnormal ((H j).subgroupOf B))
    (covers : FiniteTorsionCovers B) :
    ∃ U : (i : I) → FiniteIndexNormalSubgroup (P i),
      ∀ (N : (i : I) → Subgroup (P i)), (∀ i, (N i).Normal) → (∀ i, (N i).FiniteIndex) →
        (∀ i, N i ≤ (U i).toSubgroup) →
      let π := QuotientGroup.mk' (Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations P N))
      let ρ := π.subgroupMap B
      π.ker ≤ B ∧ ∀ j (r : B.map π),
        Infinite (((H j).subgroupOf B).map ρ ⊓
          (((H j).subgroupOf B).map ρ).map (MulAut.conj r).toMonoidHom : Subgroup _) →
          r ∈ ((H j).subgroupOf B).map ρ := by
  let _ := WNPlane.projectLaw B
  let _ : Fintype (Label B P) := Fintype.ofFinite _
  let A (j : Label B P) := peripheral B P j.1 j.2.out
  let X (j : J) := (H j).subgroupOf B
  obtain ⟨V,gen,n,K,Q,S,hyper,q₁,q₂⟩ := cover_auxiliary_marking B P H m C hyp qc qh
  have am' := reduced_almost_malnormal B P am
  have individual (j : J) (x : B)
      (big : Infinite (X j ⊓ (X j).map (MulAut.conj x).toMonoidHom : Subgroup B)) : x ∈ X j := by
    by_contra outside
    rw [malnormal j x outside] at big
    exact @not_finite _ big inferInstance
  have eq_group : @Electric.Combing.toGroup B (@WNPlane.projectLaw B B.toGroup) = B.toGroup := Group.ext rfl
  obtain ⟨threshold,stable⟩ := auxiliary_avoidance_for_groups eq_group n K Q S hyper A X q₁ q₂ am'
    (fun j => full_in_normal_cover B P (full j)) individual covers
  let L (i : I) (q : Classes B P i) := (threshold ⟨i,q⟩).toSubgroup
  let _ (i : I) (q : Classes B P i) : (L i q).FiniteIndex := (threshold ⟨i,q⟩).isFiniteIndex'
  have _ (i : I) : Finite (Classes B P i) :=
    Finite.of_surjective (Quotient.mk _ : G ⧸ B → Classes B P i) Quotient.mk_surjective
  obtain ⟨U,intoB,below⟩ := selected_threshold B P (Classes B P) (fun _ q => q.out) L
  refine ⟨U,?_⟩
  intro N normal finite small π ρ
  let M (j : Label B P) := localKernel B P N j.1 j.2.out
  have from_ : ∀ i, N i ≤ domain B P i := fun i => (small i).trans (intoB i)
  have inside : raw P N ⊆ B := by rintro _ ⟨i,x,rfl⟩; exact from_ i x.property
  have closed : π.ker = Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.relations P N) := QuotientGroup.ker_mk' _
  have keep : π.ker ≤ B := closed.symm ▸ Subgroup.normalClosure_le_normal inside
  have induced_kernel : ρ.ker = Subgroup.normalClosure (raw A M) := by
    change ρ.ker = Subgroup.normalClosure (reducedRelations B P N)
    rw [←reduced_closure B P N normal from_,←kernel B (raw P N) inside,←show π.ker = Subgroup.normalClosure (raw P N) from closed]
    ext b
    change ρ b = 1 ↔ π b.val = 1
    exact (show ρ b = 1 ↔ (ρ b).val = (1 : B.map π).val from Subtype.ext_iff)
  exact ⟨keep,stable M (fun j => local_normal B P N normal j.1 j.2.out)
    (fun j => local_finite_index B P N finite j.1 j.2.out) (fun j => below N small j.1 j.2)
    ρ (π.subgroupMap_surjective B) induced_kernel⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.cover_auxiliary_marking
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.restricted_auxiliary_fillings
