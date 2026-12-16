import WNBassFoldedLeaf
import WNSurfaceGraphIntermediateAtlas
import WNSurfaceGraphIntermediateValence
namespace WellNestedWordProblem.BassSerre.CyclicVertex.FoldedLeaf
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G V X:Type} [Group G] {t:Rooted V} {a:Action G V t} {d:Domain a} {o:Orbit a}
variable [DecidableEq X] [Fintype X] [Fintype (Ports d o)] {u:Fix a (d.point o)≃*FreeGroup X} (W:FoldedLeaf d o u)
local notation "M" => W.maximum.toRealization
variable (two:(system W.words).MiddleTwoRegular W.maximum.gluing)
noncomputable def orient : OrientedLinks (foldedDiagram M):=(system W.words).middleOrientation W.maximum.gluing two
noncomputable def chartMap (p:FoldedPieces M (W.orient two)) : FreeGroup (FoldedBasis M (W.orient two) p)→*G:=
  W.marking.embed.comp (intoRose M (W.orient two) p)
theorem chart_faithful (p:FoldedPieces M (W.orient two)) : Function.Injective (W.chartMap two p):=
  (Subtype.val_injective.comp W.marking.basis.injective).comp (subgroup M (W.orient two) p)
theorem chart_quadratic (p:FoldedPieces M (W.orient two)) :
    Function.Bijective (letterAt (rimWord M (W.orient two) p)):=rim_census _ _ _

private theorem rotate (b:Bool) (y r:G) (n:ℕ) : signed b (r*y*r⁻¹)^n=r*signed b y^n*r⁻¹:=by
  have eq:signed b (r*y*r⁻¹)=(MulAut.conj r) (signed b y):=by cases b <;> simp [signed,MulAut.conj_apply,mul_assoc]
  rw [eq,←map_pow]; rfl

theorem chart_boundary (p:FoldedPieces M (W.orient two)) (j:FoldedRims M (W.orient two) p) :
    let index:=facePort M j.val
    Conjugate (W.chartMap two p (value FreeGroup.of (rimWord M (W.orient two) p j)))
      (signed index.2 (valueAtPort d o W.generator index.1:G)^multiplicity M j.val) := by
  obtain ⟨s,eq⟩:=projected_rim M (W.orient two) p j
  let f:=W.marking.embed
  let idx:=facePort M j.val
  have marked:f (value FreeGroup.of (W.words idx.1))=(W.marking.turn idx.1:G)*(valueAtPort d o W.generator idx.1:G)*(W.marking.turn idx.1:G)⁻¹:=
    congrArg Subtype.val (W.marking.reads idx.1)
  refine ⟨f s*(W.marking.turn idx.1:G),?_⟩
  change f (intoRose M _ p _)=_
  rw [eq,map_mul,map_mul,map_inv,map_pow,←signed_map,marked,rotate]
  dsimp only [idx]
  group

#print axioms chart_quadratic
#print axioms chart_boundary
end WellNestedWordProblem.BassSerre.CyclicVertex.FoldedLeaf
