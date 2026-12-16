import WNSurfaceGraphPresentation
import WNSurfaceGraphGaugeCoordinates
namespace WellNestedWordProblem.SurfaceGraph.Presentation
open WellNestedWordProblem.SurfaceGraph.Spanning
variable {V E Q:Type} {A:V→Type} [∀v,Group (A v)] [Group Q] (D:Graph A E)
variable (π:Q→*PiOne D) (copy:PiOne D→*Q) (retract:∀x,π (copy x)=x)
variable (τ:∀v,A v→*Q) (over_:∀v x,π (τ v x)=inclusion D v x)
variable (L R:E→Q) (lp:∀e,π (L e)=1) (rp:∀e,π (R e)=1)
variable (left:∀e,τ (D.src e) (D.first e)=L e*copy (inclusion D (D.src e) (D.first e))*(L e)⁻¹)
variable (right:∀e,τ (D.dst e) (D.second e)=R e*copy (inclusion D (D.dst e) (D.second e))*(R e)⁻¹)

def adjusted (e:E) := L e*copy (edgeGen D e)*(R e)⁻¹
def vertexLift : LocalAction (H:=Q) D where
  atVertex:=τ
  cross:=adjusted D copy L R
  edge e:=by rw [left,right,attach_eq D e,map_mul,map_mul,map_inv]; unfold adjusted; group

theorem neutral_tree (e:E) (mem:inTree D.tree e) : edgeGen D e=1 :=
  PresentedGroup.one_of_mem (rels:=relators D) (Law.tree (D:=D) e mem)

theorem trivial_frame (v:V) : gauge D.tree (edgeGen D) v=1 := by
  apply uniquely D.tree (edgeGen D) (fun _=>1) rfl _ v
  intro e he; rw [neutral_tree D e he,one_mul]

include retract lp rp in
theorem adjusted_projects (e:E) : π (adjusted D copy L R e)=edgeGen D e := by
  simp [adjusted,lp,rp,retract]

include retract lp rp in
theorem frame_projects (v:V) : π (gauge D.tree (adjusted D copy L R) v)=1 := by
  rw [←gauge_map]
  have eq:π∘adjusted D copy L R=edgeGen D:=funext (adjusted_projects D π copy retract L R lp rp)
  rw [eq,trivial_frame]

include retract over_ lp rp in
/-- Transporters at both ends of an edge survive the presentation.
On the original spanning tree their images project to the identity,
so the normalized homomorphism really is a section. -/
theorem normalized_section :
    π.comp (representation D (vertexLift D copy τ L R left right))=MonoidHom.id (PiOne D) := by
  let d:=vertexLift D copy τ L R left right
  have frames (v:V):π (gauge D.tree d.cross v)=1:=frame_projects D π copy retract L R lp rp v
  apply PresentedGroup.ext
  rintro (⟨v,x⟩|e)
  · change π (representation D d (inclusion D v x))=inclusion D v x
    rw [vertex_value]; change π (gauge D.tree d.cross v*τ v x*(gauge D.tree d.cross v)⁻¹)=_
    simp [frames,over_]
  · change π (representation D d (edgeGen D e))=edgeGen D e
    have edge:representation D d (edgeGen D e)=move D d e:=PresentedGroup.toGroup.of ..
    rw [edge]
    change π (gauge D.tree d.cross (D.src e)*adjusted D copy L R e*(gauge D.tree d.cross (D.dst e))⁻¹)=_
    simp [frames,adjusted_projects D π copy retract L R lp rp]

#print axioms normalized_section
end WellNestedWordProblem.SurfaceGraph.Presentation
