import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralLeaves
import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
namespace WellNestedWordProblem.BassSerre.PathImmersion.Peripheral
open MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance
variable {G H U V I J:Type} [Group G] [Group H] {t:Rooted U} {A:Diagram V G}
variable {a:Action H U t} {φ:G→*H}
variable {v:I→V} {r:I→G} {point:I→U}

/-- Recover the full essential morphism of group pairs from the marked
leaves of an open development. The peripheral test uses all source
elements and the actual translated endpoints in the target tree. -/
def toRelative (m:Target A a φ) (D:LeafData m v r point)
    (faithful:Function.Injective φ) (paths:∀i j (x:G),∃p:Word A (v i) (v j),p.value=x)
    (target:J→H) (center:J→U) (fixed:∀j,a.act (target j) (center j)=center j)
    (port:I→J) (degree:I→ℕ) (positive:∀i,0<degree i) (sign:I→Bool) (turn:I→H)
    (position:∀i,point i=a.act (turn i) (center (port i)))
    (reads:∀i,φ (r i)=turn i*(signed (sign i) (target (port i)))^(degree i)*(turn i)⁻¹):
    Hom target r where
  hom:=φ
  faithful:=faithful
  port:=port
  degree:=degree
  positive:=positive
  sign:=sign
  turn:=turn
  reads:=reads
  essential:=by
    intro i j x same hit
    have stays:target (port j)∈WNPlane.FreeFactors.Fix a (center (port j)):=fixed _
    have h:=(Subgroup.zpowers_le.mpr stays) hit
    change a.act ((turn j)⁻¹*φ x*turn i) (center (port j))=center (port j) at h
    have moves:a.act (φ x) (point i)=point j:=by
      rw [position,position,same]
      calc a.act (φ x) (a.act (turn i) (center (port j))) = a.act (φ x*turn i) (center (port j)) := (act_mul ..).symm
           _ = a.act (turn j*((turn j)⁻¹*φ x*turn i)) (center (port j)) := by congr 1;group
           _ = a.act (turn j) (center (port j)) := by rw [act_mul,h]
    obtain ⟨w,eq⟩:=paths j i x
    obtain ⟨id,belongs⟩:=marked_cosets m D j i w (eq ▸ moves)
    exact ⟨id.symm,eq ▸ belongs⟩
#print axioms toRelative
end WellNestedWordProblem.BassSerre.PathImmersion.Peripheral
