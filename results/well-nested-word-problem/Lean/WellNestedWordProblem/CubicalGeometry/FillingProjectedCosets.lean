import WellNestedWordProblem.CubicalGeometry.FillingHeightDescent

/-! Equivariance of projection on the labelled coset space and
the exact stabilizer image for a single projected coset. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G A I : Type} [GroupLaw G] [Group A] {H:I→Subgroup G}

theorem project_rep (π:G→*A) (i:I) (r:G) :
    projectCoset H π (representative H i r)=representative (fun j=>(H j).map π) i (π r) := by
  let q := (QuotientGroup.mk r : G ⧸ H i)
  have mem : q.out⁻¹*r∈H i := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  apply congrArg (Coset.mk i)
  exact QuotientGroup.eq.mpr ⟨_,mem,by change π (q.out⁻¹*r)=(π q.out)⁻¹*π r; simp⟩

theorem project_smul (π:G→*A) (g:G) (u:Coset H) :
    projectCoset H π (g • u) = π g • projectCoset H π u := by
  obtain ⟨i,q⟩ := u
  let r := q.out
  have old : representative H i r=⟨i,q⟩ := congrArg (Coset.mk i) (QuotientGroup.out_eq' q)
  rw [←old]
  have tr (g r : G) : representative H i (g*r)=g • representative H i r := by
    simpa using translate_rep H g i r 1 (H i).one_mem
  have tr' (a b : A) : representative (fun j => (H j).map π) i (a*b) = a • representative _ i b := by
    simpa using translate_rep (fun j => (H j).map π) a i b 1 ((H i).map π).one_mem
  rw [←tr,project_rep,project_rep,map_mul,tr']

theorem project_singleton (π : G→*A) [DecidableEq (Coset H)] [DecidableEq (Coset (fun i => (H i).map π))]
    (u : Coset H) :
    (pointwise G {u}).map π=pointwise A {projectCoset H π u} := by
  ext a
  constructor
  · rintro ⟨g,hg,rfl⟩
    have fix := (mem_fixingSubgroup_iff G).mp hg u (Finset.mem_singleton_self u)
    apply (mem_fixingSubgroup_iff A).mpr
    intro y hy
    obtain rfl : y=projectCoset H π u := Finset.mem_singleton.mp hy
    rw [←project_smul,fix]
  · intro hg
    have h := (mem_fixingSubgroup_iff A).mp hg (projectCoset H π u) (Finset.mem_singleton_self _)
    have mem := (fixes_rep (fun i => (H i).map π) u.label (π u.coset.out) a).mp h
    obtain ⟨b,hb,eq⟩ := mem
    refine ⟨u.coset.out*b*u.coset.out⁻¹,?_,?_⟩
    · apply (mem_fixingSubgroup_iff G).mpr
      intro x hx
      have eqx : x=u := Finset.mem_singleton.mp hx
      subst x
      exact (fixes_coset H u _).mpr (by simpa [mul_assoc] using hb)
    · rw [map_mul,map_mul,map_inv,eq]
      group

theorem pointwise_insert {X : Type} [MulAction A X] [DecidableEq X] (x : X) (s : Finset X) :
    pointwise A (insert x s)=pointwise A {x}⊓pointwise A s := by
  ext g
  simp [mem_fixingSubgroup_iff]

#print axioms project_singleton
end WellNestedWordProblem.CubicalGeometry.Depth
