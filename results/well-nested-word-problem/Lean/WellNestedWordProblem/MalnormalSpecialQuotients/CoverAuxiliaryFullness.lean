import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.FullyElliptic
import WellNestedWordProblem.MalnormalSpecialQuotients.AlmostMalnormal

/-! Restricting a full auxiliary group to a normal cover gives a
full group for its double-coset peripheral family. Individual
edge-group malnormality passes through sufficiently deep fillings. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

variable {G I : Type} [Group G] (B : Subgroup G) [B.Normal] (P : I → Subgroup G)

theorem full_in_normal_cover {H : Subgroup G} (full : TreeFilling.Full P H) :
    TreeFilling.Full (fun j : Label B P => peripheral B P j.1 j.2.out) (H.subgroupOf B) := by
  intro j x large n
  let i := j.1
  let q := j.2.out
  let A := peripheral B P i q
  let L := H.subgroupOf B
  let z := x.val * q.out⁻¹
  let from_ := (A ⊓ L.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup B)
  let to_ := (P i ⊓ H.map (MulAut.conj z⁻¹).toMonoidHom : Subgroup G)
  let f (u : from_) : to_ := ⟨q.out * u.val.val * q.out⁻¹,by
    refine ⟨(mem_peripheral B P i q u.val).mp u.property.1,?_⟩
    obtain ⟨v,hv,read⟩ := u.property.2
    refine ⟨v.val,hv,?_⟩
    have value : x.val⁻¹ * v.val * x.val = u.val.val := by
      have h := congrArg Subtype.val read
      change x.val⁻¹ * v.val * (x.val⁻¹)⁻¹ = u.val.val at h
      rwa [inv_inv] at h
    change z⁻¹ * v.val * (z⁻¹)⁻¹ = q.out * u.val.val * q.out⁻¹
    rw [←value]
    dsimp only [z]
    group⟩
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val eq))))
  let _ : Infinite from_ := large
  have big := Infinite.of_injective f inj
  let w : P i := ⟨q.out*n.val.val*q.out⁻¹,(mem_peripheral B P i q n.val).mp n.property⟩
  have good := full i z big w
  change x.val*n.val.val*x.val⁻¹ ∈ H
  change z*(q.out*n.val.val*q.out⁻¹)*z⁻¹ ∈ H at good
  have eq : z*(q.out*n.val.val*q.out⁻¹)*z⁻¹ = x.val*n.val.val*x.val⁻¹ := by
    dsimp only [z]
    group
  exact eq ▸ good

end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup

variable {G T J I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
variable (H : J → Subgroup G)

theorem individually_almost_malnormal_images [Fintype I] [Fintype J] (C Q S : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q) (qh : ∀ j, IsQuasiconvex m (H j) S)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) →
      i = j ∧ r ∈ P i)
    (apart : ∀ j (r : G), Infinite (H j ⊓ (H j).map (MulAut.conj r).toMonoidHom : Subgroup G) → r ∈ H j) :
    ∃ d : ℕ, ∀ {A : Type} [GroupLaw A] {N : (i : I) → Subgroup (P i)}, (∀ i, (N i).Normal) → Deep m N d →
      ∀ (π : G →* A), Function.Surjective π → π.ker = Subgroup.normalClosure (relations P N) →
        (∀ i, Finite ((π.comp (P i).subtype).range)) → (∀ j, Compatible P N (H j)) →
        ∀ j (r : A), Infinite ((H j).map π ⊓ ((H j).map π).map (MulAut.conj r).toMonoidHom : Subgroup A) →
          r ∈ (H j).map π := by
  classical
  have single (j : J) := almost_malnormal_images (m := m) (P := P) (H := fun _ : Unit => H j)
    C Q S hyp qc (fun _ => qh j) am (fun _ _ r infinite => ⟨Subsingleton.elim ..,apart j r infinite⟩)
  choose d prop using single
  refine ⟨Finset.univ.sup d,?_⟩
  intro A _ N normal deep π onto ker finite ok j r infinite
  have local_ := deep.mono (Finset.le_sup (f := d) (Finset.mem_univ j))
  exact (prop j normal local_ π onto ker finite (fun _ => ok j) () () r infinite).2

end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.full_in_normal_cover
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.FillingWords.individually_almost_malnormal_images
