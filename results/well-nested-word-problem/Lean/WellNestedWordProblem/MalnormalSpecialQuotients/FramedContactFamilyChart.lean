import WellNestedWordProblem.MalnormalSpecialQuotients.FramedHorizontalCollarSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalWallCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.ContactVoltageBankAction
import WellNestedWordProblem.MalnormalSpecialQuotients.ContactCollarSpacing
import WellNestedWordProblem.MalnormalSpecialQuotients.CommonEdgeCutBank

/-! Build the local chart with all its incident edge ports from a
single framed vertex development. The finite voltage refinement
changes the labels of finite walls while preserving the physical
edge cuts and the original group slice. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W I T : Type} [GroupLaw G] [MulAction G W] [Fintype I] {ev : T → G}
variable (frame : List W) (sign : W → G → Bool)
local notation "Γ" => (G×WallFrame frame)
local instance instGroupLawProdWallFrame_wNMSQTFramedContactFamilyChart : GroupLaw (G × WallFrame frame) := WNPlane.projectLaw (G × WallFrame frame)
local instance instGroupProdWallFrame_wNMSQTFramedContactFamilyChart : Group (G × WallFrame frame) := Electric.Combing.toGroup (G × WallFrame frame)
local instance instMonoidProdWallFrame_wNMSQTFramedContactFamilyChart : Monoid (G × WallFrame frame) := (Electric.Combing.toGroup (G × WallFrame frame)).toMonoid
variable {seeds : List (Set (G × WallFrame frame))} (disc : Discrete seeds)
local instance instMulActionProdWallFrameOrientedWalls_wNMSQTFramedContactFamilyChart : MulAction (G × WallFrame frame) (OrientedWalls seeds) := orientedWallAction seeds
variable {N : Subgroup (G × WallFrame frame)} [N.Normal] [N.FiniteIndex]
local instance instFiniteOrbitSubtypeProdWallFrameMemSubgroupOrientedWalls_wNMSQTFramedContactFamilyChart : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
local notation "Cross" => (finiteCrossingLabels (point N (V:=OrientedWalls seeds)) (oppositeWallOrbit N (seeds:=seeds)))
local notation "Label" => (WallOrbitAlphabet (seeds:=seeds) N)
local instance instFintypeWallOrbitAlphabetProdWallFrame_wNMSQTFramedContactFamilyChart : Fintype Label := Fintype.ofFinite _
variable (K : ContactArtinChart N disc)
local instance instFiniteVProdWallFrame_wNMSQTFramedContactFamilyChart : Finite K.V := K.finite
variable (P : I → Subgroup G) (F : I → Type) [∀ i, MulAction (P i) (F i)]
variable (b : ∀ i, F i ↪ W) (C : FramedPrincipalCollars (Q:=WallFrame frame) disc P)
local notation "base" => (fun i => Coset.mk (H:=P) i (QuotientGroup.mk 1))
local notation "site" => (groupSite disc)

private def framedGroupInclusion : G →* Γ where
  toFun g := (g,1)
  map_one' := rfl
  map_mul' _a _b := Prod.ext rfl (one_mul (1 : WallFrame frame)).symm

@[instance_reducible] private def baseChartSliceAction : MulAction G (sites K.model K.origin) where
  smul g x := K.chart ((framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g (K.chart.symm x))
  one_smul x := by
    let _ := framedPrincipalSliceAction (Q:=WallFrame frame) disc
    change K.chart ((1 : G) • K.chart.symm x) = x
    rw [one_smul, K.chart.apply_symm_apply]
  mul_smul a b x := by
    let _ := framedPrincipalSliceAction (Q:=WallFrame frame) disc
    change K.chart ((a*b) • K.chart.symm x) = K.chart (a • K.chart.symm (K.chart (b • K.chart.symm x)))
    rw [mul_smul, K.chart.symm_apply_apply]

omit [MulAction G W] in
private theorem base_chart_slice_natural (g : G) (x : Vertices seeds) :
    K.chart ((framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g x) =
      (baseChartSliceAction frame disc K).smul g (K.chart x) := by
  change _ = K.chart ((framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g (K.chart.symm (K.chart x)))
  rw [K.chart.symm_apply_apply]

structure FramedVertexIncidenceCharts (m : Marking ev) where
  chart : ProperVertexWallChart m
  boundaries : ∀ i : I,
    letI := groupPointAction (P i)
    letI := orientedEdgeWallAction (H:=P i) (K:=F i)
    VertexBoundaryChart chart (P i).subtype
      (orientedEdgeWallSide (fun (k : F i) (h : P i) => sign (b i k) h.val))

set_option maxHeartbeats 2450000 in
set_option synthInstance.maxHeartbeats 300000 in
include K C in
theorem framed_contact_family_has_incidence_charts
    (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)
    (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer Γ x))
    (mapNat : ∀ i (h : P i) k, b i (h • k) = h.val • b i k)
    (natural : ∀ (g : G) w x, sign (g • w) (g*x) = sign w x)
    (present : ∀ w, framedDistinguishedCut frame sign w ∈ orbits seeds)
    (distinct : ∀ {w z : W}, w ≠ z → framedDistinguishedCut frame sign w ≠ framedDistinguishedCut frame sign z ∧
      framedDistinguishedCut frame sign w ≠ (framedDistinguishedCut frame sign z)ᶜ)
    (visible : ∀ i k, ∃ x ∈ P i, ∃ y ∈ P i, sign (b i k) x ≠ sign (b i k) y)
    (edgeProper : ∀ i r, {g : P i | (physicalSeparators
      (fun (w : F i) (g : P i) => sign (b i w) g.val) 1 g).ncard ≤ r}.Finite) :
    Nonempty (FramedVertexIncidenceCharts sign P F b m) := by
  classical
  let _ := baseChartSliceAction frame disc K
  let B (c : Coset P) := K.chart '' C.carrier c
  let S := retainedCollarRead frame sign K.chart P F b
  obtain ⟨p, reads, seen⟩ := framed_collar_system_has_physical_retained_banks frame sign disc K.chart P F b C
    natural K.ir K.isometric present distinct visible
  let active := relativeArtinActive p
  have occupied (c : Coset P) : (B c).Nonempty := by
    obtain ⟨i,q⟩ := c
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
    exact ⟨_,site ((g,1) : Γ),C.contains i g,rfl⟩
  have cv (c : Coset P) := image_convex_in_isometric_chart K.chart K.isometric (C.convex c)
  have overlap {c d : Coset P} (ne : c ≠ d) :=
    image_has_overlap_bound_in_isometric_chart K.chart K.isometric (C.overlap ne)
  have hor := framed_collar_uniform_horizontal_separation frame sign disc K.chart P F b C K.isometric
    (base_chart_slice_natural frame disc K) mapNat natural present p reads edgeProper
  obtain ⟨J,⟨space⟩⟩ := K.has_spaced_collars B active C.δ C.bound
    (four_point_in_isometric_chart K.chart K.isometric C.hyperbolic) occupied cv overlap hor
  let ρ := QuotientGroup.mk' J.toSubgroup
  let Y := finiteCover K.model (ambientArtinVoltage N disc K.noSwap ρ)
  let y₀ : K.V × ((G × WallFrame frame) ⧸ N → Artin Cross ⧸ J.toSubgroup) := (K.origin,1)
  let φ := K.refinedChart ρ
  let e := K.refinedDevelopment ρ
  let _ := K.refinedSiteAction ρ
  let _ : MulAction G (sites Y y₀) := MulAction.compHom (sites Y y₀) (framedGroupInclusion frame)
  let A (c : Coset P) : Set (sites Y y₀) := φ '' C.carrier c
  have images : (fun c => e '' B c) = A := by
    funext c
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,by change φ z = φ (K.chart.symm (K.chart z)); rw [K.chart.symm_apply_apply]⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨K.chart z,⟨z,hz,rfl⟩,by change φ (K.chart.symm (K.chart z))=φ z; rw [K.chart.symm_apply_apply]⟩
  have pack : SpacedArtinCollars Y y₀ A active K.ir C.δ C.bound := images ▸ space
  have chartIso := K.refined_chart_isometric ρ
  have chartNat (g : G) (x : Vertices seeds) :
      φ ((framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g x) = g • φ x := by
    change _ = φ (translatePrincipalSite disc ((g,1) : Γ) (φ.symm (φ x)))
    rw [φ.symm_apply_apply]
    rfl
  let R := retainedCollarRead frame sign φ P F b
  have sameRead (c : Coset P) (k : F c.label) (x : sites K.model K.origin) :
      R c k (e x) = S c k x := by
    change framedCutRead frame sign (retainedCollarBank P F b c k) (φ.symm (φ (K.chart.symm x))) = _
    rw [φ.symm_apply_apply]
    rfl
  have newReads (c : Coset P) (k : F c.label) (x y : sites Y y₀) :
      R c k x ≠ R c k y ↔ developedArtinSign (p c k) x ≠ developedArtinSign (p c k) y := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [sameRead,sameRead,reads]
    change nativeArtinSign (p c k) x.val ≠ nativeArtinSign (p c k) y.val ↔
      nativeArtinSign (p c k) (e x).val ≠ nativeArtinSign (p c k) (e y).val
    rw [K.refined_development_coordinates ρ, K.refined_development_coordinates ρ]
  have newSeen (c : Coset P) (k : F c.label) : ∃ x ∈ A c, ∃ y ∈ A c, R c k x ≠ R c k y := by
    obtain ⟨x,hx,y,hy,diff⟩ := seen c k
    exact ⟨e x, images ▸ Set.mem_image_of_mem e hx, e y, images ▸ Set.mem_image_of_mem e hy,
      by rwa [sameRead,sameRead]⟩
  have move := framed_chart_collar_moves disc φ chartNat P C
  have iso := framed_chart_isometric_action disc φ chartIso chartNat
  have chosen := relative_artin_active_is_equivariant K.ir iso A pack.convex p R newReads newSeen
    (fun g c => retainedCollarWallMove P F g c)
    (retained_collar_read_equivariant frame sign disc φ P F b mapNat natural chartNat)
  have labels (g : G) (x y : OccupiedArtinBank Y y₀) :
      occupiedBankLabel (moveOccupiedArtinBank K.ir iso g x) =
        occupiedBankLabel (moveOccupiedArtinBank K.ir iso g y) ↔ occupiedBankLabel x = occupiedBankLabel y :=
    K.occupied_bank_labels_translate_iff ρ ((g,1) : Γ) x y
  let _ : Finite (Orbit G (sites Y y₀)) := framed_chart_has_finite_site_orbits disc φ chartNat family
  have proper := framed_chart_metric_action_proper disc φ chartIso chartNat family stabs
  have balls (x : sites Y y₀) : {y | (metric Y y₀).d x y ≤ 1}.Finite :=
    (WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_metric_proper Y y₀ x 1).subset (fun y hy => ((metric Y y₀).symm y x).le.trans hy)
  have cofinite := framed_chart_collar_point_orbits_finite disc φ chartIso chartNat P C
  let root := φ (site ((1,1) : Γ))
  let chart := spacedArtinVertexWallChart A active K.ir pack iso move labels chosen root m δ hyp balls cofinite proper
  refine ⟨⟨chart, fun i => ?_⟩⟩
  let _ := groupPointAction (P i)
  let c := base i
  let port (h : P i) : A c :=
    ⟨φ (site ((h.val,1) : Γ)), ⟨_,by
      have same : representative P i h.val = c := by
        apply congrArg (Coset.mk i)
        apply QuotientGroup.eq.mpr
        change h.val⁻¹ * (1 : G) ∈ P i
        rw [mul_one]
        exact (P i).inv_mem h.property
      exact same ▸ C.contains i h.val,rfl⟩⟩
  have stable (h : P i) : h.val • c = c := base_collar_fixed P i h
  have portNat (h x : P i) : (port (h*x)).val = h.val • (port x).val := by
    change φ (site ((h.val*x.val,1) : Γ)) = h.val • φ (site ((x.val,1) : Γ))
    rw [←chartNat,slice_group_site_moves]
  have signNat (h : P i) (k : F i) x : R c (h • k) (h.val • x) = R c k x := by
    have transport := retained_collar_read_equivariant frame sign disc φ P F b mapNat natural chartNat h.val c k x
    change R (h.val • base i) (retainedCollarWallMove P F h.val (base i) k) (h.val • x) =
      R (base i) k x at transport
    rw [retained_wall_move_at_base P F i h k] at transport
    have reads (s : Coset P) (eq : s=c) (w : F s.label) (match_ : HEq w (h • k)) :
        R s w (h.val • x) = R c (h • k) (h.val • x) := by
      subst s
      cases match_
      rfl
    exact (reads _ (stable h) _ (heq_of_eq rfl)).symm.trans transport
  apply Classical.choice
  exact spaced_artin_vertex_boundary_chart (K:=F i) (S:=P i) A active K.ir pack iso move labels chosen root
    m δ hyp balls cofinite proper (P i).subtype c stable (p c) (R c) (newReads c) (newSeen c)
    (by
      intro _ _
      exact not_not) signNat port 1 portNat _ (fun k h =>
      retained_base_bank_reads_slice frame sign disc φ P F b present i k h.val)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.framed_contact_family_has_incidence_charts
