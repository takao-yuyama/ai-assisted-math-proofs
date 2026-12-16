import WellNestedWordProblem.MalnormalSpecialQuotients.BoundedFiniteWallTracks
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCutLocal

/-! Read wall labels along an actual path in the voltage cover
and identify the corresponding positive edges in its development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L V Q : Type} [Finite V] [Group Q] {E : L → L → Prop}
variable (X : Local E V) (o : V) (ρ : Artin E→*Q)

def voltagePoint (x : sites X o) : V×Q := (proj X o x,ρ x.val)

theorem lift_voltage_path (x : sites X o) {y : V×Q} {g : Artin E}
    (p : Path (finiteCover X ρ) (voltagePoint X o ρ x) g y) :
    ∃ z : sites X o, z.val=x.val*g ∧ voltagePoint X o ρ z=y := by
  obtain ⟨native,read⟩ := transfer X ρ p
  have path := (reaches X o x).append native
  let z : sites X o := ⟨x.val*g,y.1,path⟩
  have base : proj X o z=y.1 :=
    (actionHom X z.val).injective ((path_action X (reaches X o z)).trans (path_action X path).symm)
  have volt : ρ z.val=y.2 := by
    change ρ (x.val*g)=y.2
    rw [map_mul,read]
    rfl
  exact ⟨z,rfl,Prod.ext base volt⟩

omit [Finite V] in
private theorem finite_wall_equal_of_edge_projection {a : L} (d : DevelopedEdge X o a)
    {x y : V×Q} (step : (finiteCover X ρ).edge a x y)
    (starts : voltagePoint X o ρ d.initial=x) (ends : voltagePoint X o ρ d.terminal=y) :
    d.finiteWall ρ=wall (finiteCover X ρ) a step := by
  have to' : (proj X o d.terminal,ρ (d.initial.val*gen E a))=y := by
    rw [←d.advance]
    exact ends
  apply congrArg (Quot.mk (opposite (finiteCover X ρ)))
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext starts to')

/-- The finite wall labels represented by actual edges with both
endpoints in the specified developed carrier. -/
def finiteCarrierWalls (B : Set (sites X o)) : Set (Hyperplane (finiteCover X ρ)) :=
  {w | ∃ (a : L) (d : DevelopedEdge X o a), d.initial∈B ∧ d.terminal∈B ∧ d.finiteWall ρ=w}

omit [Finite V] in
private theorem matched_edge_of_label {a : L} {B : Set (sites X o)} (u : DevelopedEdge X o a)
    (inside : u.finiteWall ρ∈finiteCarrierWalls X o ρ B) :
    ∃ v : DevelopedEdge X o a, v.initial∈B ∧ v.terminal∈B ∧ u.finiteWall ρ=v.finiteWall ρ := by
  obtain ⟨b,v,left,right,eq⟩ := inside
  have sameColor : b=a := congrArg (DoubleDot.color (finiteCover X ρ)) eq
  subst b
  exact ⟨v,left,right,eq.symm⟩

/-- A word read after cutting away all other finite walls has
a matching developed edge at every step. -/
theorem wall_matches_of_cut_reading (B : Set (sites X o)) (x : sites X o) (w : Word L)
    (y : V×Q)
    (path : Reads (CutLocal.cut (finiteCover X ρ) (finiteCarrierWalls X o ρ B)ᶜ)
      (voltagePoint X o ρ x) w y) : WordWallMatches X o ρ B x w := by
  classical
  let Y := finiteCover X ρ
  let F := finiteCarrierWalls X o ρ B
  let Z := CutLocal.cut Y Fᶜ
  intro a s p r split
  obtain ⟨mid,before,remainder⟩ := reads_split Z p ((a,s)::r) (split ▸ path)
  have nextEdge : ∃ next : V×Q, CutLocal.allowed Y Fᶜ s a mid next := by
    cases remainder with
    | cons _ h _ =>
      exact ⟨_,by cases s <;> exact h⟩
  obtain ⟨next,edge,retained⟩ := nextEdge
  have prefixPath := CutLocal.forget Y Fᶜ (path_of_reads Z before)
  obtain ⟨u,ru,pu⟩ := lift_voltage_path X o ρ x prefixPath
  cases s with
  | true =>
    obtain ⟨v,rv,pv⟩ := lift_voltage_path X o ρ x (prefixPath.plus a edge)
    have advance : v.val=u.val*gen E a := by rw [rv,ru,mul_assoc]
    have onBase : Path X (proj X o u) (gen E a) (proj X o v) := by
      have p' := (reaches X o u).reverse.append (reaches X o v)
      rwa [advance,inv_mul_cancel_left] at p'
    let d : DevelopedEdge X o a := ⟨u,v,advance,positive_edge_of_path X a onBase⟩
    have eq : d.finiteWall ρ=wall Y a edge := finite_wall_equal_of_edge_projection X o ρ d edge pu pv
    have support : d.finiteWall ρ∈F := eq.symm ▸ not_not.mp retained
    obtain ⟨v',left,right,same⟩ := matched_edge_of_label X o ρ d support
    exact ⟨d,v',ru,left,right,same⟩
  | false =>
    obtain ⟨v,rv,pv⟩ := lift_voltage_path X o ρ x (prefixPath.minus a edge)
    have advance : u.val=v.val*gen E a := by rw [rv,ru,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]
    have onBase : Path X (proj X o v) (gen E a) (proj X o u) := by
      have p' := (reaches X o v).reverse.append (reaches X o u)
      rwa [advance,inv_mul_cancel_left] at p'
    let d : DevelopedEdge X o a := ⟨v,u,advance,positive_edge_of_path X a onBase⟩
    have eq : d.finiteWall ρ=wall Y a edge := finite_wall_equal_of_edge_projection X o ρ d edge pv pu
    have support : d.finiteWall ρ∈F := eq.symm ▸ not_not.mp retained
    obtain ⟨v',left,right,same⟩ := matched_edge_of_label X o ρ d support
    have readOrigin : d.initial.val=origin E a (x.val*eval E p) false := by
      change v.val=x.val*eval E p*(gen E a)⁻¹
      simpa only [mul_assoc] using rv
    exact ⟨d,v',readOrigin,left,right,same⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wall_matches_of_cut_reading
