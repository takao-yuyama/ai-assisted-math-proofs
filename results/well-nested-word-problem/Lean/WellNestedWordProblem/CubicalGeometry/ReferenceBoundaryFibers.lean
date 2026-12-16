import WellNestedWordProblem.CubicalGeometry.FilledBoundaryReferences

/-! A reference fibre embeds into the sheets at one crossing,
with a bit for the incident side. Thus the reference stabilizer
has finite orbits on the boundary components above it. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)

theorem filled_reference_germ_has_anchor {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (b : FilledColorBoundary disc K loops P label paint j) (e : E) (c : Z→Fin (k+1))
    (given : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) e c∈
      filledBoundaryReference disc K loops P label N k paint j b) :
    ∃ d : Bool,∃ s : U,
      let f := if d then Rev e else e
      b.val.2=Oriented f ∧ (Src f,s)∈b.val.1 := by
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let support := filledColorBoundarySupport disc K loops P label paint j
  let p := b.property.choose
  have atB : key p=b := Subtype.ext b.property.choose_spec
  change _∈filledReferenceGerms disc K loops label N (k+1) (k+1) p.val.1 (support (key p))
    (paint p.val.2) at given
  obtain ⟨f,inside,side,reads|reads⟩ := given
  · have same : e=f := ((CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mp reads).1
    subst f
    have supportHere : Src e∈support b := atB ▸ inside
    obtain ⟨⟨v,s⟩,site,projection⟩ := supportHere.1
    refine ⟨false,s,?_,?_⟩
    · have orient : b.val.2=Oriented p.val.1 := (congrArg (fun z=>z.val.2) atB).symm
      exact orient.trans (Subtype.ext side.symm)
    · simpa only [Bool.false_eq_true,ite_false,←projection] using site
  · have same : e=Rev f := ((CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mp reads).1
    have original : f=Rev e := (filled_germ_reverse_involutive disc K f).symm.trans (congrArg Rev same).symm
    subst f
    have supportHere : Src (Rev e)∈support b := atB ▸ inside
    obtain ⟨⟨v,s⟩,site,projection⟩ := supportHere.1
    refine ⟨true,s,?_,?_⟩
    · have orient : b.val.2=Oriented p.val.1 := (congrArg (fun z=>z.val.2) atB).symm
      exact orient.trans (Subtype.ext side.symm)
    · simpa only [ite_true,←projection] using site

theorem filled_reference_germ_has_type {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (b : FilledColorBoundary disc K loops P label paint j) (e : E) (c : Z→Fin (k+1))
    (given : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) e c∈
      filledBoundaryReference disc K loops P label N k paint j b) :
    Same N (k+1) c (paint b.property.choose.val.2) (filledGermColorLabel disc K loops label e) := by
  change _∈filledReferenceGerms disc K loops label N (k+1) (k+1) _ _
    (paint b.property.choose.val.2) at given
  obtain ⟨f,_,_,reads|reads⟩ := given
  · exact ((CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mp reads).2
  · exact ((CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mp reads).2

theorem filled_reference_has_finite_boundary_fiber [Finite U] {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    {R : Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))} (nonempty : R.Nonempty) :
    Finite {b : FilledColorBoundary disc K loops P label paint j //
      filledBoundaryReference disc K loops P label N k paint j b=R} := by
  classical
  obtain ⟨t,inR⟩ := nonempty
  obtain ⟨⟨e,c⟩,rfl⟩ := Quotient.mk_surjective t
  let proofBit (d : Bool) := if d then Rev e else e
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let support := filledColorBoundarySupport disc K loops P label paint j
  let ref := filledBoundaryReference disc K loops P label N k paint j
  let F := {b : FilledColorBoundary disc K loops P label paint j // ref b=R}
  have anchor (b : F) : ∃ d : Bool,∃ s : U,b.val.val.2=Oriented (proofBit d) ∧
      (Src (proofBit d),s)∈b.val.val.1 := by
    have there : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) e c∈ref b.val :=
      b.property.symm ▸ inR
    exact filled_reference_germ_has_anchor disc K loops P label N k paint j b.val e c there
  choose bit sheet orient member using anchor
  apply Finite.of_injective (fun b : F=>(bit b,sheet b))
  intro b c eq
  have bits : bit b=bit c := congrArg Prod.fst eq
  have sheets : sheet b=sheet c := congrArg Prod.snd eq
  have common : (Src (proofBit (bit b)),sheet b)∈c.val.val.1 := by
    rw [bits,sheets]
    exact member c
  obtain ⟨p,hp⟩ := b.val.property
  obtain ⟨q,hq⟩ := c.val.property
  have hp' : key p=b.val := Subtype.ext hp
  have hq' : key q=c.val := Subtype.ext hq
  have inP : (Src (proofBit (bit b)),sheet b)∈(key p).val.1 := hp'.symm ▸ member b
  have inQ : (Src (proofBit (bit b)),sheet b)∈(key q).val.1 := hq'.symm ▸ common
  have path : ReflTransGen P.liftedEdge p.val.2 q.val.2 :=
    (show ReflTransGen P.liftedEdge p.val.2 (Src (proofBit (bit b)),sheet b) from inP).trans
      (P.reverse_lifted_path (show ReflTransGen P.liftedEdge q.val.2 (Src (proofBit (bit b)),sheet b) from inQ))
  have chamber : b.val.val.1=c.val.val.1 := by
    rw [←hp',←hq']
    exact reached_sites_eq_of_reach P.liftedEdge (fun {_ _}=>P.lifted_edge_symm) path
  have wall : b.val.val.2=c.val.val.2 :=
    (orient b).trans ((congrArg (fun d=>Oriented (proofBit d)) bits).trans (orient c).symm)
  exact Subtype.ext (Subtype.ext (Prod.ext chamber wall))

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_has_finite_boundary_fiber

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_germ_has_type
