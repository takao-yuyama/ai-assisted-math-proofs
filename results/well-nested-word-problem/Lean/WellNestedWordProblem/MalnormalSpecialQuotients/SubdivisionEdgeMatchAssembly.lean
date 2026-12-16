import WellNestedWordProblem.MalnormalSpecialQuotients.OneEdgeWallMatches
import WellNestedWordProblem.MalnormalSpecialQuotients.SubdivisionTransverseWalls

/-! The two halves of an original edge have disjoint geometric
orbits. Their wall matchings can be united on the subdivided tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {V : Type} {X : SimpleGraph V} {W : V→Type}

def WallMatches.merge (F J : WallMatches X W)
    (disjoint : ∀ {u v} (x : W u) (y z : W v),
      F.related ⟨u,x⟩ ⟨v,y⟩ → J.related ⟨u,x⟩ ⟨v,z⟩ → False) : WallMatches X W where
  related x y := F.related x y ∨ J.related x y
  edge := fun h=>h.elim F.edge J.edge
  symm := fun h=>h.elim (fun h=>.inl (F.symm h)) (fun h=>.inr (J.symm h))
  atMostOne := by
    intro u v x y z left right
    rcases left with l|l <;> rcases right with r|r
    · exact F.atMostOne x y z l r
    · exact (disjoint x y z l r).elim
    · exact (disjoint x z y r l).elim
    · exact J.atMostOne x y z l r

namespace Subdivision

variable {G : Type} [GroupLaw G] [MulAction G V]
variable (tree : X.IsTree) (o : V) (moves : WNPlane.TreeAction.Preserves G X)

theorem midpoint_of_reversed_dart (d : X.Dart) : dartMidpoint tree o d.symm=dartMidpoint tree o d := by
  apply (dart_midpoint_eq_iff tree o _ _).mpr
  rcases dart_midpoint_ends tree o d with ⟨p,q⟩|⟨p,q⟩
  · exact .inr ⟨p,q⟩
  · exact .inl ⟨p,q⟩

theorem subdivision_without_inversions :
    letI := action tree o moves
    WithoutInversions G (graph tree o) := by
  let _ := action tree o moves
  intro g u v edge crosses _
  exact subdivision_types tree o moves g u (crosses.symm ▸ edge)

theorem opposite_half_orbits_disjoint (safe : WithoutInversions G X) (d : X.Dart) :
    letI := action tree o moves
    ∀ g : G,¬Cross G (firstHalfDart tree o d).fst (firstHalfDart tree o d).snd
      (g • (firstHalfDart tree o d.symm).fst) (g • (firstHalfDart tree o d.symm).snd) := by
  let _ := action tree o moves
  intro g hit
  obtain ⟨h,p|p⟩ := hit
  · have first : h • d.fst=g • d.snd := Sum.inl.inj p.1
    have second : h • (Sum.inr (dartMidpoint tree o d) : Node tree o)=
        g • (Sum.inr (dartMidpoint tree o d.symm) : Node tree o) := p.2
    rw [midpoint_of_reversed_dart] at second
    have fix : h⁻¹*g∈MulAction.stabilizer G (Sum.inr (dartMidpoint tree o d) : Node tree o) := by
      change (h⁻¹*g) • (Sum.inr (dartMidpoint tree o d) : Node tree o)=_
      rw [mul_smul,←second,inv_smul_smul]
    rw [stabilizer_of_midpoint tree o moves safe d] at fix
    have front : (h⁻¹*g) • d.snd=d.snd := fix.2
    rw [mul_smul,←first,inv_smul_smul] at front
    exact (X.ne_of_adj d.adj) front
  · have eq : h • (Sum.inl d.fst : Node tree o)=g • Sum.inr (dartMidpoint tree o d.symm) := p.1
    rw [smul_primary,smul_midpoint] at eq
    cases eq

variable {U K₁ K₂ : Type} [MulAction G U] (proj : U→Node tree o)
variable (natural : letI := action tree o moves; ∀ (g : G) x,proj (g • x)=g • proj x)
variable (d : X.Dart) (f₁ g₁ : K₁↪U) (f₂ g₂ : K₂↪U)

include natural in
theorem two_half_matching_relations_disjoint (safe : WithoutInversions G X)
    (first₁ : ∀ k,proj (f₁ k)=(firstHalfDart tree o d).fst)
    (last₁ : ∀ k,proj (g₁ k)=(firstHalfDart tree o d).snd)
    (first₂ : ∀ k,proj (f₂ k)=(firstHalfDart tree o d.symm).fst)
    (last₂ : ∀ k,proj (g₂ k)=(firstHalfDart tree o d.symm).snd)
    {x y z : U} (same : proj y=proj z)
    (left : edgeOrbitMatching (G:=G) f₁ g₁ x y) (right : edgeOrbitMatching (G:=G) f₂ g₂ x z) : False := by
  let _ := action tree o moves
  obtain ⟨g,k,⟨a,b⟩|⟨a,b⟩⟩ := left <;> obtain ⟨h,j,⟨c,e⟩|⟨c,e⟩⟩ := right
  all_goals
    have fore := congrArg proj (a.symm.trans c)
    have back := (congrArg proj b).symm.trans (same.trans (congrArg proj e))
    simp only [natural,first₁,last₁,first₂,last₂] at fore back
    apply opposite_half_orbits_disjoint tree o moves safe d h
  · exact ⟨g,.inl ⟨fore,back⟩⟩
  · exact ⟨g,.inr ⟨fore,back⟩⟩
  · exact ⟨g,.inr ⟨back,fore⟩⟩
  · exact ⟨g,.inl ⟨back,fore⟩⟩

end Subdivision
end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.opposite_half_orbits_disjoint
