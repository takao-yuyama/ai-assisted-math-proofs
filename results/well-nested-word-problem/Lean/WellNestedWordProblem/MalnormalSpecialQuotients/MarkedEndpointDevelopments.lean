import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalBoundaryBankStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentDartFamilies
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedChamberCarriers

/-! Choose the first special deck groups of the two endpoint
chambers so that their boundary markings read the same finite-index
subgroup of the original edge group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section
set_option quotPrecheck false

variable {G V T : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {seeds : List (Set G)} {ev : T → G}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart,transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds)
local notation "D" => (regionDistance (principal seeds 1))
local notation "Proj" => (transverseDualProjection project tree distinct included)
local notation "Bank" => (transverseDualBank project tree distinct included)

def atVertexChamber (v : V) : Set (Vertices seeds) := {x | Proj x=v}

include moves projectMoves in
theorem at_vertex_chamber_is_invariant (v : V) :
    letI := vertexAction disc
    ∀ (h : MulAction.stabilizer G v) {x : Vertices seeds},
      x∈atVertexChamber tree project distinct included v → h.val • x∈atVertexChamber tree project distinct included v := by
  let _ := vertexAction disc
  intro h x atX
  change Proj (h.val • x)=v
  rw [transverse_projection_equivariant project tree distinct included moves projectMoves disc]
  exact (congrArg (h.val • ·) atX).trans h.property

variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (mark : ∀ i : Orbit G V,OrbitMarking m i)
variable (e : X.Dart)
local notation "H" => (edgeGroup G e.fst e.snd)
local notation "q" => (fun b : Bool=>vertexClass G (chosenEndpoint e.fst e.snd b))
local notation "A" => (fun b : Bool=>MulAction.stabilizer G (q b).out)
local notation "Cmb" => (fun b : Bool=>atVertexChamber tree project distinct included (q b).out)
local notation "keep" => (fun b : Bool=>at_vertex_chamber_is_invariant tree moves project projectMoves distinct included disc (q b).out)
local notation "Bnk" => (fun b : Bool=>Bank (markedIncidentDart moves e.adj (q b) ⟨b,rfl⟩).val)
local notation "inc" => (endpointIncidence (G:=G) e.fst e.snd)

structure MarkedEndpointDevelopment (b : Bool) (S : Subgroup H) (root : Cmb b) where
  deck : Subgroup (A b)
  index : deck.FiniteIndex
  trace : deck.comap (inc b)=S
  chart : DevelopedChamber disc (keep b) deck root

private theorem image_of_finite_index_in_quasiconvex_range
    {F B L : Type} [Group F] [GroupLaw B] {gens : L→B} (m₀ : Marking gens)
    (f : F→*B) (K : Subgroup F) [K.FiniteIndex] (near : ∃ R,IsQuasiconvex m₀ f.range R) :
    ∃ R,IsQuasiconvex m₀ (K.map f) R := by
  obtain ⟨R,d⟩ := near
  have below : K.map f≤f.range := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  have eq : (K.map f).subgroupOf f.range=K.map f.rangeRestrict := by
    ext x
    exact ⟨by rintro ⟨h,hh,read⟩; exact ⟨h,hh,Subtype.ext read⟩,
      by rintro ⟨h,hh,read⟩; exact ⟨h,hh,congrArg Subtype.val read⟩⟩
  let _ : ((K.map f).subgroupOf f.range).FiniteIndex :=
    eq.symm ▸ Subgroup.FiniteIndex.map_of_surjective K f.rangeRestrict_surjective
  exact finite_index_in_ambient_is_quasiconvex m₀ _ below d

include moves projectMoves hyp in
set_option maxHeartbeats 1300000 in
theorem marked_endpoint_developments_with_common_trace
    (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (qc : ∀ x y,X.Adj x y→∃ R,IsQuasiconvex m (edgeGroup G x y) R)
    (models : ∀ i : Orbit G V,VirtualFiniteSpecialModel (MulAction.stabilizer G i.out))
    (sep : ∀ i : Orbit G V, QuasiconvexSubgroupSeparability (mark i).marking)
    (root : ∀ b : Bool,Cmb b) :
    ∃ S : Subgroup H, S.FiniteIndex ∧ ∀ b : Bool,
      Nonempty (MarkedEndpointDevelopment tree moves project projectMoves distinct included disc e b S (root b)) := by
  let _ := vertexAction disc
  have cv (b : Bool) : Convex D (Cmb b) :=
    transverse_dual_chamber_convex project tree distinct included (q b).out
  have bank (b : Bool) : HasOrbitBank (A b) (Cmb b) :=
    transverse_dual_chamber_orbit_bank project tree distinct included moves projectMoves disc family (q b).out
  have cover (b : Bool) :=
    principal_chamber_special_contact_cover disc family stabs (cv b) (A b) (keep b) (bank b)
      m C hyp (models (q b)) (root b) (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup (A b)))
  choose N _ contact _ free _ using cover
  let S := (N false).toSubgroup.comap (inc false) ⊓ (N true).toSubgroup.comap (inc true)
  let _ : S.FiniteIndex := inferInstanceAs
    ((N false).toSubgroup.comap (inc false) ⊓ (N true).toSubgroup.comap (inc true)).FiniteIndex
  have incl (b : Bool) : S.map (inc b)≤(N b).toSubgroup := by
    apply Subgroup.map_le_iff_le_comap.mpr
    cases b
    · exact inf_le_left
    · exact inf_le_right
  refine ⟨S,inferInstance,fun b=>?_⟩
  let j := q b
  let Z := (⟨b,rfl⟩ : IncidentEnd e.fst e.snd j)
  have sepS : @SubsetSeparable (A b) (A b).toGroup (S.map (inc b) : Set (A b)) := by
    let law : GroupLaw (A b) := @WNPlane.projectLaw (A b) (A b).toGroup
    let _ := law
    let E := @Electric.Combing.toGroup (A b) law
    let _ : Group (A b) := E
    let f : H →* (A b) := inc b
    have near : ∃ R, SetConvex (wordDistance (mark j).marking) (f.range : Set (A b)) R :=
      marked_incident_peripherals_are_quasiconvex e.fst e.snd m mark moves e.adj qc j Z
    obtain ⟨k,hk⟩ := image_of_finite_index_in_quasiconvex_range (mark j).marking f S near
    have separated : @SubsetSeparable (A b) E (S.map f : Set (A b)) :=
      separate_subgroup_as_set _ (sep j _ k hk)
    have eq : E=(A b).toGroup := Group.ext rfl
    exact Eq.mp (congrArg (fun group => @SubsetSeparable (A b) group (S.map f : Set (A b))) eq) separated
  have injective : Function.Injective (inc b) := incidence_at_injective e.fst e.snd j Z
  obtain ⟨K,idx,trace,⟨D₀⟩⟩ := developed_chamber_with_exact_edge_trace disc (keep b) family stabs
    (cv b) (bank b) (N b) (contact b) (root b) (free b) (inc b) injective S (incl b) sepS
  exact ⟨⟨K,idx,trace,D₀⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_endpoint_developments_with_common_trace
