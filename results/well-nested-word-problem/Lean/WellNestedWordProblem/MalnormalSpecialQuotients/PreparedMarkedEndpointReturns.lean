import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEndpointDevelopments
import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedDeckElevationReturns
import WellNestedWordProblem.MalnormalSpecialQuotients.RestrictedIncidentBank

/-! The incident boundary banks in a developed endpoint chamber
form the convex family used to prepare a preferred elevation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section
set_option quotPrecheck false

variable {G V T : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {seeds : List (Set G)} {ev : T → G}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds)
local notation "D" => (regionDistance (principal seeds 1))
local notation "Bank" => (transverseDualBank project tree distinct included)
variable (m₀ : Marking ev) (e : X.Dart) (b : Bool)
local notation "H" => (edgeGroup G e.fst e.snd)
local notation "v" => (vertexClass G (chosenEndpoint e.fst e.snd b))
local notation "A" => (MulAction.stabilizer G (v).out)
local notation "Jd" => (IncidentDart (X:=X) (v).out)
local notation "p" => (markedIncidentDart moves e.adj v ⟨b,rfl⟩)
local notation "η" => (endpointIncidence (G:=G) e.fst e.snd b)
variable {S : Subgroup (edgeGroup G e.fst e.snd)}
variable {root : atVertexChamber tree project distinct included (vertexClass G (chosenEndpoint e.fst e.snd b)).out}
variable (P : MarkedEndpointDevelopment tree moves project projectMoves distinct included disc e b S root)
local notation "M" => P.deck
local notation "Xc" => P.chart.localModel
local notation "o" => P.chart.base
local notation "form" => P.chart.groupChart

def developedIncidentCarrier (d : Jd) : Set (sites Xc o) := P.chart.boundaryInSites (Bank d.val)

theorem incident_bank_in_endpoint_chamber (d : Jd) :
    Bank d.val⊆atVertexChamber tree project distinct included (v).out := by
  intro x inside
  exact (transverse_dual_bank_in_chamber project tree distinct included d.val inside).trans d.property

include moves projectMoves in
theorem developed_incident_carrier_moves (g : M) (d : Jd) :
    letI := incidentDartAction moves (v).out
    letI := Development.deck Xc o
    developedIncidentCarrier tree moves project projectMoves distinct included disc e b P (g.val • d)=
      form g • developedIncidentCarrier tree moves project projectMoves distinct included disc e b P d := by
  let _ := vertexAction disc
  let _ := incidentDartAction moves (v).out
  let _ := Development.deck Xc o
  let _ := dualSubsetAction disc A (at_vertex_chamber_is_invariant tree moves project projectMoves distinct included disc (v).out)
  let chart := P.chart.siteChart
  have actual :
      Bank (g.val • d : Jd).val = g.val.val • Bank d.val :=
    (principal_boundary_bank_moves tree moves project projectMoves distinct included disc g.val.val d.val).symm
  change chart '' (Subtype.val ⁻¹' Bank (g.val • d : Jd).val) =
    form g • (chart '' (Subtype.val ⁻¹' Bank d.val))
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [Set.mem_preimage,actual] at hy
    obtain ⟨z,hz,eq⟩ := hy
    let u := (⟨z,incident_bank_in_endpoint_chamber tree project distinct included e b d hz⟩ :
      atVertexChamber tree project distinct included (v).out)
    have same : y=g • u := Subtype.ext eq.symm
    have moved : chart (g • u)=form g • chart u := Subtype.ext (P.chart.moves g u)
    exact ⟨chart u,⟨u,hz,rfl⟩,((congrArg chart same).trans moved).symm⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨g • u,?_ ,Subtype.ext (P.chart.moves g u)⟩
    change g.val.val • u.val∈Bank (g.val • d : Jd).val
    rw [actual]
    exact Set.smul_mem_smul_set hu

theorem developed_incident_carrier_injective (inj : Function.Injective Bank) :
    Function.Injective (developedIncidentCarrier tree moves project projectMoves distinct included disc e b P) := by
  intro a c eq
  apply Subtype.ext
  apply inj
  have read (d : Jd) :
      Subtype.val '' (P.chart.siteChart.symm '' developedIncidentCarrier tree moves project projectMoves distinct included disc e b P d)=
        Bank d.val := by
    change Subtype.val '' (P.chart.siteChart.symm '' (P.chart.siteChart '' (Subtype.val ⁻¹' Bank d.val)))=_
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      change z.val ∈ Bank d.val at hz
      simpa only [Equiv.symm_apply_apply] using hz
    · intro hx
      let z : atVertexChamber tree project distinct included (v).out :=
        ⟨x,incident_bank_in_endpoint_chamber tree project distinct included e b d hx⟩
      exact ⟨P.chart.siteChart.symm (P.chart.siteChart z),
        ⟨P.chart.siteChart z,⟨z,hx,rfl⟩,rfl⟩,congrArg Subtype.val (P.chart.siteChart.symm_apply_apply z)⟩
  rw [←read a,←read c,eq]

set_option maxHeartbeats 1600000 in
include moves projectMoves in
theorem prepared_returns_on_developed_endpoint
    (family : LocalFamily seeds) (atRoot : root.val∈Bank (p).val)
    (allBank : ∀ d, (Bank d).Nonempty) (bankInj : Function.Injective Bank)
    (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    (cross : ∀ a d : X.Dart, Cross G a.fst a.snd d.fst d.snd)
    (apart : ∀ (d : X.Dart) (g : G), Infinite (edgeGroup G d.fst d.snd ⊓
      (edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G d.fst d.snd)
    (m : OrbitMarking m₀ v)
    (B : ℕ) (hyper : Rips.FourPoint D B) :
    letI := P.chart.finiteL
    letI := P.chart.finiteV
    letI := incidentDartAction moves (v).out
    let f := P.chart.markedTraceToDeck η S P.trace
    let Y := developedIncidentCarrier tree moves project projectMoves distinct included disc e b P
    ∃ depth : FiniteIndexNormalSubgroup S, ∀ N : Subgroup S, N.FiniteIndex → N≤depth.toSubgroup →
      ∃ J : Subgroup (Artin P.chart.E), ∃ _ : J.FiniteIndex,
        Nonempty (PreparedDeckElevationReturn Xc o M form Y p f J N) := by
  let _ := P.index
  let _ := P.chart.finiteL
  let _ := P.chart.finiteV
  let _ := vertexAction disc
  let _ := Development.deck Xc o
  let _ := incidentDartAction moves (v).out
  let _ : GroupLaw A := WNPlane.projectLaw A
  let _ : GroupLaw M := WNPlane.projectLaw M
  let _ := MulAction.compHom Jd (M).subtype
  let Y := developedIncidentCarrier tree moves project projectMoves distinct included disc e b P
  let f := P.chart.markedTraceToDeck η S P.trace
  have keep := developed_incident_carrier_moves tree moves project projectMoves distinct included disc e b P
  have injY := developed_incident_carrier_injective tree moves project projectMoves distinct included disc e b P bankInj
  have inside (d : Jd) := incident_bank_in_endpoint_chamber tree project distinct included e b d
  have convex (d : Jd) : Convex (metric Xc o) (Y d) :=
    P.chart.boundary_chart_convex (Bank d.val) (transverse_dual_bank_convex project tree distinct included d.val)
  have nonempty (d : Jd) : (Y d).Nonempty := by
    obtain ⟨x,atX⟩ := allBank d.val
    exact ⟨_,(P.chart.boundaryChart (Bank d.val) (inside d) ⟨x,atX⟩).property⟩
  have compact (d : Jd) : HasOrbitBank (MulAction.stabilizer (loops Xc o) (Y d)) (Y d) :=
    P.chart.boundary_has_deck_orbit_bank (Bank d.val) (inside d)
      (incident_bank_has_restricted_orbit_bank tree moves project projectMoves distinct included disc family (v).out d.val d.property)
  have finite : HasOrbitBank M (Set.univ : Set Jd) := by
    have bank := restrict_orbit_bank_group (⊤ : Subgroup A) M (Set.univ : Set Jd)
      (marked_incident_dart_bank moves e.adj v one)
    simpa only [top_inf_eq] using bank
  have rootIn : baseSite Xc o∈Y p := P.chart.boundary_contains_base (Bank (p).val) atRoot
  have range : f.range=MulAction.stabilizer (loops Xc o) (Y p) := by
    apply P.chart.marked_trace_is_boundary_stabilizer (Bank (p).val) (inside p) η S P.trace
    rw [show η = incidenceAt e.fst e.snd v ⟨b,rfl⟩ from rfl,incidence_range_is_neighbor_edge_group]
    ext h
    have read := transverse_boundary_bank_stabilizer tree moves project projectMoves distinct included disc bankInj (p).val
    change h.val∈edgeGroup G (v).out (incidenceNeighbor e.fst e.snd v ⟨b,rfl⟩) ↔
      h.val∈MulAction.stabilizer G (Bank (p).val)
    rw [read] <;> rfl
  have stabRead (d : Jd) :
      (MulAction.stabilizer M d).map (form).toMonoidHom = MulAction.stabilizer (loops Xc o) (Y d) := by
    ext g
    obtain ⟨k,rfl⟩ := (form).surjective g
    constructor
    · rintro ⟨h,mem,eq⟩
      have same : h=k := (form).injective eq
      subst h
      have fixed : k.val • d=d := mem
      exact (keep k d).symm.trans (congrArg Y fixed)
    · intro h
      exact ⟨k,injY ((keep k d).trans h),rfl⟩
  have compare (d : Jd) (g : M) (big : Infinite (MulAction.stabilizer (loops Xc o) (Y p) ⊓
      (MulAction.stabilizer (loops Xc o) (Y d)).map (MulAut.conj (form g)).toMonoidHom : Subgroup (loops Xc o))) :
      g.val • d=p := by
    let R := MulAction.stabilizer M p ⊓ (MulAction.stabilizer M d).map (MulAut.conj g).toMonoidHom
    have reads : R.map (form).toMonoidHom = MulAction.stabilizer (loops Xc o) (Y p) ⊓
      (MulAction.stabilizer (loops Xc o) (Y d)).map (MulAut.conj (form g)).toMonoidHom := by
      rw [show R=MulAction.stabilizer M p ⊓ (MulAction.stabilizer M d).map (MulAut.conj g).toMonoidHom from rfl,
        Subgroup.map_inf _ _ _ (form).injective,stabRead,Subgroup.map_map,←stabRead d,Subgroup.map_map]
      have eq : (form).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
          (MulAut.conj (form g)).toMonoidHom.comp (form).toMonoidHom := by
        ext k
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
      rw [eq]
    let _ : Infinite (R.map (form).toMonoidHom) := reads.symm ▸ big
    have big' : Infinite R :=
      Infinite.of_injective (R.equivMapOfInjective (form).toMonoidHom (form).injective).symm ((R.equivMapOfInjective _ (form).injective).symm.injective)
    exact incident_darts_agree_from_infinite_intersection moves v cross apart M p d g big'
  have metricHyp : Rips.FourPoint (metric Xc o) B := by
    intro l k x y
    obtain ⟨l,rfl⟩ := P.chart.siteChart.surjective l
    obtain ⟨k,rfl⟩ := P.chart.siteChart.surjective k
    obtain ⟨x,rfl⟩ := P.chart.siteChart.surjective x
    obtain ⟨y,rfl⟩ := P.chart.siteChart.surjective y
    simpa only [P.chart.isometric] using hyper l.val k.val x.val y.val
  let engine := @Electric.Combing.toGroup A (@WNPlane.projectLaw A (A).toGroup)
  let marked (group : Group A) : Prop :=
    letI := group
    ∀ K : Subgroup A, K.FiniteIndex →
      letI := @WNPlane.projectLaw K K.toGroup
      ∃ (I : Type) (gen : I → K) (n : Marking gen) (C : ℕ), Rips.FourPoint (wordDistance n) C
  have supply : marked engine := by
    intro K index
    let _ := index
    obtain ⟨I,gen,n,C,hyp,_⟩ := finite_index_marking m.marking K m.δ m.hyperbolic
    exact ⟨I,gen,n,C,hyp⟩
  have agreement : engine=(A).toGroup := Group.ext rfl
  obtain ⟨_,_,internal,C₀,wordHyp⟩ := (Eq.mp (congrArg marked agreement) supply) M P.index
  let _ : Group A := (A).toGroup
  let _ : Monoid A := (A).toGroup.toMonoid
  let _ : MulAction A Jd := incidentDartAction moves (v).out
  exact sufficiently_deep_deck_elevation_is_preparable («A»:=A) Xc o M form Y p f
    (P.chart.marked_trace_injective η S P.trace (incidence_at_injective e.fst e.snd v ⟨b,rfl⟩)) range internal C₀ B wordHyp
    metricHyp P.chart.symm P.chart.ir rootIn keep injY convex nonempty compact finite compare

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.prepared_returns_on_developed_endpoint
