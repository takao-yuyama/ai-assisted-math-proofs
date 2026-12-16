import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTransverseAction
import WNGeometryQuasiconvexTransport

/-! Quasiconvexity of a developed deck orbit gives quasiconvexity
of its subgroup in the original word metric. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T L V : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {ev : T → G}
variable (X : Local E V) (o : V) (e : G ≃* loops X o) (m : Marking ev)

theorem word_quasiconvex_of_developed (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : Subgroup G) (R : ℕ) (qc : SetConvex (metric X o) (orbitSites X o (H.map (inclusion X o e))) R) :
    ∃ Q,IsQuasiconvex m H Q := by
  let D := metric X o
  let O := wordDistance m
  let φ := orbitPoint X o e
  obtain ⟨_,_,s,⟨ctrl⟩,back,_,_⟩ := local_control X o e m
  obtain ⟨M,match_⟩ := coarse_arc_correspondence ctrl C hyp
  refine ⟨M+ctrl.upper*R,?_⟩
  intro a first last i hi
  obtain ⟨b,b₀,b₁,_⟩ := geodesic X o (φ a.first) (φ a.last)
  have at_start : b.first ∈ orbitSites X o (H.map (inclusion X o e)) :=
    b₀ ▸ (show φ a.first ∈ orbitSites X o (H.map (inclusion X o e)) from ⟨a.first,first,rfl⟩)
  have at_end : b.last ∈ orbitSites X o (H.map (inclusion X o e)) :=
    b₁ ▸ (show φ a.last ∈ orbitSites X o (H.map (inclusion X o e)) from ⟨a.last,last,rfl⟩)
  have left : s b.first = a.first := (congrArg s b₀).trans (back a.first)
  have right : s b.last = a.last := (congrArg s b₁).trans (back a.last)
  obtain ⟨j,hj,near⟩ := (match_ b a left right).2 i hi
  obtain ⟨v,⟨g,hg,read⟩,dist_⟩ := qc b at_start at_end j hj
  have coord : v = φ g := Subtype.ext read.symm
  have coincides : s v = g := (congrArg s coord).trans (back g)
  have lip := ctrl.lipschitz (b.v j) v
  rw [coincides] at lip
  exact ⟨g,hg,(O.triangle (a.v i) (s (b.v j)) g).trans
    (Nat.add_le_add ((O.symm _ _).le.trans near) (lip.trans (Nat.mul_le_mul_left _ dist_)))⟩

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

def originalDeckHom : Deck X o →* G :=
  e.symm.toMonoidHom.comp (Cube.ambientDeckHom o)

omit [Fintype L] [Finite V] in
theorem original_deck_orbit_read (g : Deck X o) :
    inclusion X o e (originalDeckHom X o e g) = Cube.word g :=
  congrArg Subtype.val (e.apply_symm_apply (Cube.ambientDeckHom o g))

/-- The base of the geometric orbit may be any developed vertex. -/
theorem word_quasiconvex_of_deck_orbit (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (local_hyp : Rips.FourPoint (metric X o) K)
    (H : Subgroup (Deck X o)) (base : sites X o) (Q : ℕ)
    (qc : letI := Cube.developedDeckAction (X := X) o
      SetConvex (metric X o) (Set.range (fun h : H => h.val • base)) Q) :
    ∃ R,IsQuasiconvex m (H.map (originalDeckHom X o e)) R := by
  let _ : MulAction (Deck X o) (sites X o) := Cube.developedDeckAction o
  let D := metric X o
  let T := orbitSites X o ((H.map (originalDeckHom X o e)).map (inclusion X o e))
  let S := Set.range (fun h : H => h.val • base)
  let z := orbitPoint X o e (1 : G)
  let B := D.d base z
  have Tpoints : T = Set.range (fun h : H => h.val • z) := by
    ext v
    constructor
    · rintro ⟨g,⟨h,member,eq⟩,read⟩
      refine ⟨⟨h,member⟩,Subtype.ext ?_⟩
      rw [Cube.developed_deck_coordinate]
      change Cube.word h * inclusion X o e 1 = v.val
      rw [map_one,mul_one,←original_deck_orbit_read X o e h,eq]
      exact read
    · rintro ⟨h,rfl⟩
      refine ⟨originalDeckHom X o e h.val,⟨h.val,h.property,rfl⟩,?_⟩
      rw [Cube.developed_deck_coordinate,original_deck_orbit_read]
      change Cube.word h.val = Cube.word h.val * inclusion X o e 1
      rw [map_one,mul_one]
  have bounded : SetConvex D T (Q+4*B+K) := by
    apply hausdorff (geodesic X o) K local_hyp S T Q B qc
    · rintro y hy
      rw [Tpoints] at hy
      obtain ⟨h,rfl⟩ := hy
      refine ⟨h.val • base,⟨h,rfl⟩,?_⟩
      rw [Cube.developed_deck_isometric,D.symm]
    · rintro _ ⟨h,rfl⟩
      refine ⟨h.val • z,?_,?_⟩
      · rw [Tpoints]
        exact ⟨h,rfl⟩
      · rw [Cube.developed_deck_isometric]
  exact word_quasiconvex_of_developed X o e m C hyp _ _ bounded

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.word_quasiconvex_of_deck_orbit
