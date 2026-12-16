import WellNestedWordProblem.RelativeSurfaceMaps.PoweredSurface
import WellNestedWordProblem.RelativeSurfaceMaps.PoweredCrosscap
import WellNestedWordProblem.RelativeSurfaceMaps.SewingRank
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.SurfaceGraph.Sewing
variable {H G I J:Type} [Group H] [Group G]

/-- Signed conjugate positive powers of all physical boundary
components, with folds between distinct peripheral labels allowed in
the target description. -/
structure BoundaryLabels (f:G→*H) (r:I→G) (labels:J→H) where
  port:J→I
  onto:Function.Surjective port
  degree:J→ℕ
  positive:∀j,0<degree j
  sign:J→Bool
  turn:J→H
  reads:∀j,f ((r (port j))^(degree j))=turn j*signed (sign j) (labels j)*(turn j)⁻¹

variable {f:G→*H} {r:I→G} {labels:J→H}
theorem BoundaryLabels.live (l:BoundaryLabels f r labels) (inf:∀j,¬IsOfFinOrder (labels j)) (i:I):
    Function.Injective (fun z:ℤ=>(r i)^z):=by
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  intro fin
  obtain ⟨j,eq⟩:=l.onto i
  have x:IsOfFinOrder (f ((r (l.port j))^l.degree j)):=map_finite f (eq.symm ▸ IsOfFinOrder.pow (n:=l.degree j) fin)
  have read:f ((r (l.port j))^l.degree j)=(MulAut.conj (l.turn j)) (signed (l.sign j) (labels j)):=l.reads j
  rw [read] at x
  have h:=map_finite (MulAut.conj (l.turn j)).symm.toMonoidHom x
  change IsOfFinOrder ((MulAut.conj (l.turn j)).symm ((MulAut.conj (l.turn j)) (signed (l.sign j) (labels j)))) at h
  rw [MulEquiv.symm_apply_apply] at h
  cases b:l.sign j <;> exact inf j (by simpa [b,signed,isOfFinOrder_inv_iff] using h)

inductive PoweredSurfaceModel (labels:J→H):Prop
  | orientable (g b:ℕ) (M:Model H g (b+1)) (read:BoundaryLabels (MonoidHom.id H) M.generators.boundary labels)
  | nonorientable (r b:ℕ) (f:FreeGroup (Crosscap.Name (r+1) b)≃*H)
      (read:BoundaryLabels f.toMonoidHom (fun j=>value FreeGroup.of (Crosscap.rims (r+1) b j)) labels)

theorem PoweredSurfaceModel.quadratic [Fintype J] (h:PoweredSurfaceModel labels) (live:∀j,¬IsOfFinOrder (labels j)):
    Nonempty (QuadraticFamily labels):=by
  cases h with
  | orientable g b M l=>
    obtain ⟨F,_⟩:=powered_surface M l.port l.onto l.degree l.positive labels (MonoidHom.id H) Function.injective_id (l.live live) l.sign l.turn l.reads
    exact ⟨F⟩
  | nonorientable r b f l=>
    let raw (i:Crosscap.Faces b):=value FreeGroup.of (Crosscap.rims (r+1) b i)
    obtain ⟨F,_⟩:=powered_crosscap r b l.port l.onto l.degree l.positive (l.live live)
    let m:=Hom.signedLabels (Cover.powered raw l.port l.degree) labels f.toMonoidHom f.injective l.sign l.turn l.reads
    exact ⟨F.post m 1 (by decide) id_degree⟩
#print axioms PoweredSurfaceModel.quadratic
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
