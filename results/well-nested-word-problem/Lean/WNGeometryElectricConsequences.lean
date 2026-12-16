import WNGeometryElectric
import WNGeometrySequenceBoundary
import WNGeometryItineraries
import WNGeometryRips

/-! Four-point hyperbolicity and proper forbidden-tag peripheral balls for
one and the same finite ordinary generating set. These are the two metric
conditions in the definition of a hyperbolically embedded family. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers (Edge)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.SequenceBoundary WellNestedWordProblem.Geometry.Itineraries
variable {V G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

/-- A bottleneck gives the four-point inequality with explicit additive
error. The Gromov-product condition is handled before division by two. -/
theorem four_point {E : V→V→Prop} {D : Distance V} (X : Graph E D) {B : Nat}
    (blocked : Bottleneck E D B) : Rips.FourPoint D (4*B+3) := by
  intro x y z o
  let h := 2*B+1
  let u := D.d o x+D.d o z-D.d x z
  let v := D.d o z+D.d o y-D.d z y
  let q := min u v / 2
  have ut := D.triangle x o z
  rw [D.symm x o] at ut
  have vt := D.triangle z o y
  rw [D.symm z o] at vt
  have qt : Deep D o q x z ∧ Deep D o q z y := by dsimp [Deep,q,u,v]; constructor <;> omega
  have loss : 2*(q-h)+D.d x y≤D.d o x+D.d o y := by
    by_cases enough : h≤q
    · have p := (common_exterior X o q qt.1).trans (common_exterior X o q qt.2)
      have idx : q-h+2*B+1=q := by dsimp [h] at *; omega
      apply product_of_exterior X blocked o (q-h)
      rwa [idx]
    · have tri := D.triangle x o y
      rw [D.symm x o] at tri
      omega
  rw [D.symm z o,D.symm x o,D.symm y o]
  dsimp [q,u,v,h] at loss
  omega

def withMarking (m : Marking ev) (P : Presentation A) : Presentation A :=
  {P with ordinary := m.letters.map ev, symmetric := m.list_symmetric}

private theorem generator_in_peripheral (P : Presentation A) (sound : SoundReps A P) (j : J) :
    Peripheral A j (A.gen (A.base j)) := by
  obtain ⟨_,r,hr,_,_⟩ := P.spell j 𝟙 (P.subgroup j).unit
  have h0 := sound j false r hr 0
  have h1 := sound j false r hr 1
  have hr' : Peripheral A j r := by simpa [label,sign,MullerSchupp.CyclicWeightCoordinates.zpow,MullerSchupp.ParentCosets.pow] using h0
  have ha : Peripheral A j (A.gen (A.base j)⋆r) := by
    simpa [label,sign,MullerSchupp.CyclicWeightCoordinates.zpow,MullerSchupp.ParentCosets.pow] using h1
  simpa [GroupLaw.assoc] using (P.subgroup j).mult ha ((P.subgroup j).inverse hr')

/-- Finite generation of the ambient group and finiteness of the
peripheral family belong to the given marking and presentation. -/
def HyperbolicallyEmbedded (m : Marking ev) (P : Presentation A) : Prop :=
  (∃ C, Rips.FourPoint (metric m P) C) ∧
  ∀ j d, ∃ endpoints : List G, ∀ h, Peripheral A j h →
    (∃ n, n≤d ∧ Detour (withMarking m P) j 𝟙 h n) → h∈endpoints

/-- The marked endpoint law for the actual ordinary derivations supplies
both the electric bottleneck and four-point hyperbolicity. The original
well-nested word grammar supplies the semilinearity needed for relative
properness. A peripheral occurrence retains its tag even when its value
coincides with an ordinary generator. -/
theorem marked_grammar_electric_geometry (m : Marking ev) (P : Presentation A)
    (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=𝟙})
    {a b k K : Nat} (law : MarkedPolygonLaw (Edge ev) (metric m P) a b k K) :
    (∃ B, Bottleneck (graph m P).Adj (metric m P) B) ∧ HyperbolicallyEmbedded m P := by
  obtain ⟨C,expand⟩ := edge_expansion m P (generator_in_peripheral P sound)
  obtain ⟨B,blocked⟩ := bottleneck_of_endpoint_matching law expand
  refine ⟨⟨B,blocked⟩,⟨4*B+3,four_point (geodesic_graph m P) blocked⟩,?_⟩
  exact grammar_relative_balls (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp A (withMarking m P) sound big

#print axioms marked_grammar_electric_geometry
end WellNestedWordProblem.Geometry.Electric
