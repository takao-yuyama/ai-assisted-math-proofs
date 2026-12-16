import WellNestedWordProblem.MalnormalSpecialQuotients.FramedContactFamilyChart
import WellNestedWordProblem.MalnormalSpecialQuotients.FramedVertexDevelopment

/-! A marked proper wall bank with its incoming edge banks
gives a single system of vertex charts and port embeddings. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G H I J T L : Type} [GroupLaw G] [Group H] [Fintype I] [Fintype J]
variable {ev : T → G} (m : Marking ev) [MulAction H L]
variable (f : I → H →* G) (s : L → H → Bool)

structure VertexIncidenceWallCharts where
  chart : ProperVertexWallChart m
  port : ∀ i : I,
    letI := groupPointAction H
    letI := orientedEdgeWallAction (H:=H) (K:=L)
    VertexBoundaryChart chart (f i) (orientedEdgeWallSide s)

private def equivIncidenceRange (i : I) (inj : Function.Injective (f i)) : H ≃* (f i).range :=
  MulEquiv.ofBijective (f i).rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), (f i).rangeRestrict_surjective⟩

set_option maxHeartbeats 1900000 in
theorem marked_vertex_bank_has_ports
    (B : MarkedCutBank m J) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (model : VirtualFiniteSpecialModel G)
    (proper : ∀ r, {g : G | (physicalSeparators B.wallSide 1 g).ncard ≤ r}.Finite)
    (inj : ∀ i, Function.Injective (f i))
    (qc : ∀ i, ∃ R, IsQuasiconvex m (f i).range R)
    (almost : ∀ i j (g : G), Infinite ((f i).range ⊓ (f j).range.map (MulAut.conj g).toMonoidHom : Subgroup G) →
      i = j ∧ g ∈ (f i).range)
    (b : ∀ i, L ↪ B.Walls)
    (reads : ∀ i k h, B.wallSide (b i k) (f i h) = s k h)
    (natural : ∀ i (h : H) k,
      b i (h • k) = (cosetWallAction B.stabilizing).smul (f i h) (b i k))
    (visible : ∀ k, ∃ x y, s k x ≠ s k y)
    (edgeProper : ∀ r, {h : H | (physicalSeparators s 1 h).ncard ≤ r}.Finite) :
    Nonempty (VertexIncidenceWallCharts m f s) := by
  let P (i : I) := (f i).range
  let e (i : I) := equivIncidenceRange f i (inj i)
  let _ : MulAction G B.Walls := cosetWallAction B.stabilizing
  let _ (i : I) : MulAction (P i) L := MulAction.compHom L (e i).symm.toMonoidHom
  have f_eq (i : I) (h : H) : (e i h).val = f i h := rfl
  have natural' (i : I) (h : P i) k : b i (h • k) = h.val • b i k := by
    obtain ⟨t,rfl⟩ := (e i).surjective h
    change b i ((e i).symm (e i t) • k) = f i t • b i k
    rw [MulEquiv.symm_apply_apply]
    exact natural i t k
  have castSign (i : I) (k : L) (h : H) : B.wallSide (b i k) (e i h).val = s k h := reads i k h
  have proper' (i : I) r : {h : P i | (physicalSeparators
      (fun (k : L) (h : P i) => B.wallSide (b i k) h.val) 1 h).ncard ≤ r}.Finite := by
    apply ((edgeProper r).image (e i)).subset
    rintro h near
    obtain ⟨t, rfl⟩ := (e i).surjective h
    have equal : physicalSeparators (fun (k : L) (h : P i) => B.wallSide (b i k) h.val) 1 (e i t) =
        physicalSeparators s 1 t := by
      rw [←map_one (e i)]
      ext k
      change B.wallSide (b i k) (e i 1).val ≠ B.wallSide (b i k) (e i t).val ↔ s k 1 ≠ s k t
      rw [castSign,castSign]
    refine ⟨t,?_,rfl⟩
    change (physicalSeparators s 1 t).ncard ≤ r
    rw [←equal]
    exact near
  have visible' (i : I) (k : L) : ∃ x ∈ P i, ∃ y ∈ P i,
      B.wallSide (b i k) x ≠ B.wallSide (b i k) y := by
    obtain ⟨x,y,diff⟩ := visible k
    exact ⟨f i x, ⟨x,rfl⟩, f i y, ⟨y,rfl⟩, by rwa [reads,reads]⟩
  have bankNat : ∀ g w x, B.wallSide (g • w) (g*x) = B.wallSide w x :=
    coset_wall_side_equivariant B.stabilizing B.sign B.stable
  obtain ⟨seeds,disc,N,⟨family⟩,stabs,⟨K⟩,present,distinct⟩ :=
    framed_vertex_development_of_proper_bank B δ hyp model proper
  choose R qc' using qc
  obtain ⟨C⟩ := framed_principal_dual_has_slice_collars (Q:=WallFrame B.representatives) disc m δ hyp
    family stabs P R qc' almost
  obtain ⟨M⟩ := framed_contact_family_has_incidence_charts B.representatives B.wallSide disc K P
    (fun _ => L) b C m δ hyp family stabs natural' bankNat present distinct visible' proper'
  refine ⟨⟨M.chart, fun i => ?_⟩⟩
  let _ := groupPointAction H
  let _ := orientedEdgeWallAction (H:=H) (K:=L)
  let _ : MulAction (P i) (P i) := groupPointAction (P i)
  let _ : MulAction (P i) (OrientedEdgeWall L) := orientedEdgeWallAction
  let PChart := M.boundaries i
  refine {
    wall := PChart.wall
    site := PChart.site ∘ e i
    wall_moves := ?_
    site_moves := ?_
    reads := ?_
    constant := fun w hw x y => PChart.constant w hw (e i x) (e i y) }
  · let _ := M.chart.wallAction
    intro h k
    have answer := PChart.wall_moves (e i h) k
    change PChart.wall (( (e i).symm (e i h) • k.1.1,k.1.2),k.2) = f i h • PChart.wall k at answer
    rwa [MulEquiv.symm_apply_apply] at answer
  · let _ := M.chart.siteAction
    intro h x
    change PChart.site (e i (h*x)) = f i h • PChart.site (e i x)
    rw [map_mul]
    exact PChart.site_moves (e i h) (e i x)
  · rintro ⟨⟨k,b'⟩,d⟩ h
    rw [Function.comp_apply, PChart.reads]
    change (if d then B.wallSide (b i k) (e i h).val else !B.wallSide (b i k) (e i h).val) =
      (if d then s k h else !s k h)
    rw [castSign]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_vertex_bank_has_ports
