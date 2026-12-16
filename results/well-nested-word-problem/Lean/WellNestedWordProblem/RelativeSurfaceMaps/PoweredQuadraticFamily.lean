import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticCoverRank
import WellNestedWordProblem.RelativeSurfaceMaps.LiftedParallel
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
variable {I J X Q:Type} [Fintype I] [Fintype J] [Fintype X] [Group Q] [Fintype Q]

theorem Cover.quadratic_chart (w:I→Word X) (once:Function.Bijective (letterAt w))
    (π:FreeGroup X→*Q) (sur:Function.Surjective π) {a:J→π.ker}
    (P:Parallel (Cover.rim π sur (fun i=>value FreeGroup.of (w i))) a):
    ∃S:QuadraticFamily a,S.sheets=2 ∧ S.defect=2*(Fintype.card Q:ℤ)*((Nat.card X:ℤ)-1):=by
  classical
  let r (i:I):=value FreeGroup.of (w i)
  obtain ⟨T,root⟩:=exists_tree π sur
  let B:=basis π T root
  let W:=coveredWord π T w
  let v (x:Boundary π w):π.ker:=⟨conjugator π T w x*(Cover.turn π sur r x)⁻¹,by
    change π _=1
    rw [map_mul,map_inv,Cover.projection]
    have good:π (conjugator π T w x)=x.2.out:=by
      rw [conjugator,path_image π T root,baseSheet,inv_inv]
    rw [good,mul_inv_cancel]⟩
  have align (x:Boundary π w):B (value FreeGroup.of (W x))=v x*Cover.rim π sur r x*(v x)⁻¹:=by
    apply Subtype.ext
    change (B (value FreeGroup.of (W x))).val=(conjugator π T w x*(Cover.turn π sur r x)⁻¹)*
      (Cover.turn π sur r x*(r x.1)^orderOf (π (r x.1))*(Cover.turn π sur r x)⁻¹)*(conjugator π T w x*(Cover.turn π sur r x)⁻¹)⁻¹
    have read:(B (value FreeGroup.of (W x))).val=conjugator π T w x*(r x.1)^orderOf (π (r x.1))*(conjugator π T w x)⁻¹:=
      orbit_value π T root (w x.1) x.2
    rw [read];group
  let F:=P.rechart B.toMonoidHom B.injective v align
  let all:=covered_once π T w once
  refine ⟨F.resolveQuadratic W all,rfl,?_⟩
  rw [F.quadratic_defect W all]
  have ranks:=cover_rank π T
  rw [Nat.card_eq_fintype_card (α:=X)] 
  linarith

/-- The parallel positive powers of every physical boundary of a
quadratic spine admit an essential finite family. Its total rank
defect divided by its covering degree is the exact original defect. -/
theorem powered_quadratic (w:I→Word X) (once:Function.Bijective (letterAt w))
    (unbounded:∀i,Function.Injective (fun z:ℤ=>(value FreeGroup.of (w i))^z))
    (p:J→I) (all:Function.Surjective p) (d:J→ℕ) (pos:∀j,0<d j):
    ∃S:QuadraticFamily (Cover.powered (fun i=>value FreeGroup.of (w i)) p d),
      S.defect=(S.sheets:ℤ)*((Nat.card X:ℤ)-1):=by
  classical
  let r (i:I):=value FreeGroup.of (w i)
  obtain ⟨T,grp,fin,π,sur,⟨P⟩⟩:=Cover.exists_parallel r p d (MonoidHom.id _) Function.injective_id all unbounded pos
  obtain ⟨Q,two,defect⟩:=Cover.quadratic_chart w once π sur P
  let base:=Cover.powered r p d
  let f:=Cover.map π sur base
  let S:=Q.post f (Fintype.card T) Fintype.card_pos (Cover.sheets π sur base)
  refine ⟨S,?_⟩
  change Q.defect=((Fintype.card T*Q.sheets:ℕ):ℤ)*_
  rw [defect,two];push_cast;ring
#print axioms Cover.quadratic_chart
#print axioms powered_quadratic
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
