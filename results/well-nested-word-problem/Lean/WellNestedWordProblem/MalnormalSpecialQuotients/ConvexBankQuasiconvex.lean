import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexCarrierBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedQuasiconvexReturn
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedOrbitHullModel

/-! The group of any convex carrier with a finite orbit bank is
quasiconvex in the marking of the ambient finite local model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V T I : Type} [GroupLaw G] [Fintype L] [Finite V] [Finite I]
variable {E : L→L→Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}

theorem quasiconvex_of_finite_convex_orbit_bank
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (localHyp : Rips.FourPoint (metric X o) K)
    (P : Subgroup G) (u : I→sites X o) :
    letI := markedDeckAction X o e
    (orbitBank P u).Nonempty → Convex (metric X o) (orbitBank P u) →
      ∃ R, IsQuasiconvex m P R := by
  classical
  let _ := markedDeckAction X o e
  intro occupied convex
  let D := metric X o
  let b := baseSite X o
  let A := orbitBank P u
  let B := orbitSites X o (P.map (inclusion X o e))
  have eq : B=Set.range (fun g : P => g.val • b) := by
    ext x
    constructor
    · rintro ⟨g,hg,read⟩
      refine ⟨⟨g,hg⟩,Subtype.ext ?_⟩
      change (e g).val*1=x.val
      rw [mul_one]
      exact read
    · rintro ⟨g,rfl⟩
      refine ⟨g.val,g.property,?_⟩
      change (e g.val).val=(e g.val).val*1
      rw [mul_one]
  let _ : Fintype I := Fintype.ofFinite I
  let R := (Finset.univ : Finset I).sup (fun i => D.d (u i) b)
  have near (i : I) : D.d (u i) b≤R := Finset.le_sup (f := fun i => D.d (u i) b) (Finset.mem_univ i)
  obtain ⟨x,hx⟩ := occupied
  obtain ⟨i,_,_⟩ := hx
  have AtoB (x : sites X o) (hx : x∈A) : ∃ y∈B, D.d x y≤R := by
    obtain ⟨j,g,rfl⟩ := hx
    exact ⟨g.val • b,eq.symm ▸ ⟨g,rfl⟩,(marked_deck_isometric X o e g.val (u j) b).le.trans (near j)⟩
  have BtoA (y : sites X o) (hy : y∈B) : ∃ x∈A, D.d y x≤R := by
    obtain ⟨g,rfl⟩ := eq ▸ hy
    refine ⟨g.val • u i,⟨i,g,rfl⟩,?_⟩
    rw [marked_deck_isometric X o e g.val b (u i),D.symm]
    exact near i
  have qcA : SetConvex D A 0 := by
    intro p h₀ h₁ j hj
    have between : D.d p.first (p.v j)+D.d (p.v j) p.last=D.d p.first p.last := by
      rw [p.from_first j hj,p.to_last j hj,p.endpoints]
      omega
    exact ⟨p.v j,convex p.first h₀ p.last h₁ (p.v j) between,(D.refl _).le⟩
  exact word_quasiconvex_of_developed X o e m C hyp P _ <|
    hausdorff (geodesic X o) K localHyp A B 0 R qcA BtoA AtoB

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.quasiconvex_of_finite_convex_orbit_bank
