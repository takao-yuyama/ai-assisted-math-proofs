import WellNestedWordProblem.RelativeSurfaceMaps.CylinderOrbitSeparation
import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedRoots
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
attribute [local instance] WNPlane.projectInstance
variable {X V:Type} [DecidableEq X] {t:Rooted V} {a:Action (FreeGroup X) V t} (A:Atlas a)

noncomputable def coreRoots (clean:A.DistinctCenters) (o:A.Old):
    Roots (Fix a (A.domain.point o.val)) A.Center (A.Port o) where
  word c:=cyclicWord (A.root c:FreeGroup X)
  positive c:=positive_word _ (fun unit=>A.infinite c (unit ▸ IsOfFinOrder.one))
  reduced c:=cyclically_reduced _
  root i:=A.target ⟨o,i⟩
  base i:=across A.domain o.val i*conjugator (A.root (A.target ⟨o,i⟩):FreeGroup X)
  degree i:=A.index ⟨o,i⟩
  positiveDegree i:=A.positive _ _
  shift:=A.positiveRim o
  reads i:=by
    let r:FreeGroup X:=A.root (A.target ⟨o,i⟩)
    let z:=conjugator r
    let b:=FreeGroup.mk (cyclicWord r)
    let n:=A.index ⟨o,i⟩
    have eq:r=(MulAut.conj z) b:=normalized r
    have power:r^n=(MulAut.conj z) (b^n):=(congrArg (fun x=>x^n) eq).trans (map_pow _ _ _).symm
    rw [A.positive_attached]
    change (MulAut.conj (across A.domain o.val i)) (r^n)=(across A.domain o.val i*z)*b^n*(across A.domain o.val i*z)⁻¹
    rw [power];simp only [MulAut.conj_apply];group
  separate:=A.positive_separate o clean

/-- The threshold uses the center roots of the original tree, independently
of the edge indices or the old vertex chosen. -/
noncomputable def sharedPeriod:=∏c:A.Center,(cyclicWord (A.root c:FreeGroup X)).length

theorem core_unique (clean:A.DistinctCenters) (o:A.Old)
    (p q:(A.coreRoots clean o).elevations.Visit) (h:Fix a (A.domain.point o.val))
    (start:(h:FreeGroup X)*(A.coreRoots clean o).elevations.location p=(A.coreRoots clean o).elevations.location q)
    (same:∀k:Fin A.sharedPeriod,((A.coreRoots clean o).elevations.viewed p).step k.val=((A.coreRoots clean o).elevations.viewed q).step k.val):
    p=q ∧ h=1:=(A.coreRoots clean o).unique_elevation p q h start same

#print axioms core_unique
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
