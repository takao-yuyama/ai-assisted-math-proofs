import WellNestedWordProblem.AnnulusSplitting.OrbitFaceArcs
import WNFaceSegmentGraph

/-! The clipped tracks in a triangular face have a finite segment
graph. If the two terminals are the specified cut points, that graph
contains a polygonal path between them. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open SimpleGraph

noncomputable section

set_option maxHeartbeats 850000

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusClippedFacePath {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

local notation "Cover" => CosetCover v (1 : G)

variable {A : PositionedRegularCut v a} {g : G} {i : Bool} {f : CoverCell v 1 3}
variable {active : Finset ℤ}

variable (arcs : ∀ j : active, ClippedOrbitFaceArc A g i j.val f)

private def clippedOrbitEndpointPoint (A : PositionedRegularCut v a) (g : G) (i : Bool)
    (f : CoverCell v 1 3) (active : Finset ℤ)
    (parts : ∀ j : active, ClippedOrbitFaceArc A g i j.val f) (j : active) (finish : Bool) : Cover :=
  @ClippedOrbitFaceArc.endpoint V G _ _ _ K v a A g i j.val f (parts j) finish


abbrev ClippedOrbitFaceVertex (parts : ∀ j : active, ClippedOrbitFaceArc A g i j.val f) : Type :=
  {z : Cover // ∃ (j : active) (finish : Bool), clippedOrbitEndpointPoint A g i f active parts j finish = z}

def clippedOrbitFaceEndpoint (j : active) (finish : Bool) : ClippedOrbitFaceVertex arcs :=
  ⟨clippedOrbitEndpointPoint A g i f active arcs j finish, ⟨j, finish, rfl⟩⟩

/-- The segments of the face with their actual geometric endpoints. -/
def clippedOrbitFaceGraph : SimpleGraph (ClippedOrbitFaceVertex arcs) :=
  faceSegmentGraph (fun j => clippedOrbitFaceEndpoint arcs j false)
    (fun j => clippedOrbitFaceEndpoint arcs j true)
    (fun j eq => (arcs j).endpoint_ne (congrArg Subtype.val eq))

theorem clippedOrbitFaceVertex_mem_face (x : ClippedOrbitFaceVertex arcs) : x.val ∈ range (f.realization (by decide)) := by
  obtain ⟨j, b, eq⟩ := x.property
  exact eq ▸ ((arcs j).endpoint_in_clip_face b).2

private theorem endpoint_iff_mem_clipped (x : ClippedOrbitFaceVertex arcs) (j : active) :
    (clippedOrbitFaceEndpoint arcs j false = x ∨ clippedOrbitFaceEndpoint arcs j true = x) ↔
      x.val ∈ clippedShoreBoundary (A.geometricSideOrbit g i) j.val := by
  constructor
  · rintro (eq | eq)
    · exact (congrArg Subtype.val eq) ▸ ((arcs j).endpoint_in_clip_face false).1
    · exact (congrArg Subtype.val eq) ▸ ((arcs j).endpoint_in_clip_face true).1
  · intro hx
    obtain ⟨k, b, eq⟩ := x.property
    by_cases same : k = j
    · subst k
      cases b
      · exact Or.inl (Subtype.ext eq)
      · exact Or.inr (Subtype.ext eq)
    · have different : k.val ≠ j.val := fun h => same (Subtype.ext h)
      have shared : x.val ∈ clippedShoreBoundary (A.geometricSideOrbit g i) k.val := eq ▸ ((arcs k).endpoint_in_clip_face b).1
      obtain ⟨finish, equal⟩ := (arcs j).exists_endpoint_of_shared_point different
        ⟨hx, clippedOrbitFaceVertex_mem_face arcs x⟩ shared
      cases finish
      · exact Or.inl (Subtype.ext equal)
      · exact Or.inr (Subtype.ext equal)

variable {p : CutEdge v a A.shore → EdgePosition}
variable (positions : A.positions = p ∘ projectRegularCutEdge v a)
variable (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
variable (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
variable (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
variable (last : ∀ x : CosetCover v (1 : G), ∃ e o : ℤ,
  (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))

include positions distinct outside dim nested last in
private theorem pieces_eq_of_same_endpoints {j k : active}
    (same : (clippedOrbitFaceEndpoint arcs j false = clippedOrbitFaceEndpoint arcs k false ∧
      clippedOrbitFaceEndpoint arcs j true = clippedOrbitFaceEndpoint arcs k true) ∨
      (clippedOrbitFaceEndpoint arcs j false = clippedOrbitFaceEndpoint arcs k true ∧
      clippedOrbitFaceEndpoint arcs j true = clippedOrbitFaceEndpoint arcs k false)) : j = k := by
  by_contra different
  have other : k.val ≠ j.val := fun eq => different (Subtype.ext eq.symm)
  have one := (arcs j).shared_points_subsingleton positions distinct outside dim nested last other
  apply (arcs j).endpoint_ne
  have endpoint_in (b : Bool) (c : Bool)
      (eq : clippedOrbitFaceEndpoint arcs j b = clippedOrbitFaceEndpoint arcs k c) :
      (arcs j).endpoint b ∈
        (clippedShoreBoundary (A.geometricSideOrbit g i) j.val ∩ range (f.realization (by decide))) ∩
          clippedShoreBoundary (A.geometricSideOrbit g i) k.val := by
    have samePoint : (arcs j).endpoint b = (arcs k).endpoint c := congrArg Subtype.val eq
    exact ⟨(arcs j).endpoint_in_clip_face b, samePoint.symm ▸ ((arcs k).endpoint_in_clip_face c).1⟩
  rcases same with ⟨first, lastEnd⟩ | ⟨first, lastEnd⟩
  · exact one (endpoint_in false false first) (endpoint_in true true lastEnd)
  · exact one (endpoint_in false true first) (endpoint_in true false lastEnd)

include positions distinct outside dim nested last in
private theorem ncard_faceClips_at_terminal {j : active} {finish : Bool} (atEnd : (arcs j).IsTerminal finish) :
    ({k : active | clippedOrbitEndpointPoint A g i f active arcs j finish ∈
      clippedShoreBoundary (A.geometricSideOrbit g i) k.val} : Set (↑active : Type)).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨j, ?_⟩
  ext k
  change clippedOrbitEndpointPoint A g i f active arcs j finish ∈
    clippedShoreBoundary (A.geometricSideOrbit g i) k.val ↔ k ∈ ({j} : Set (↑active : Type))
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra ne
    exact (arcs j).terminal_avoids_other_piece positions distinct outside dim nested last atEnd
      (fun eq => ne (Subtype.ext eq)) hx
  · intro equal
    subst k
    exact ((arcs j).endpoint_in_clip_face finish).1

private theorem ncard_faceClips_at_joint
    (complete : ∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide))).Nonempty → n ∈ active)
    {j : active} {finish : Bool} (atJoint : ¬ (arcs j).IsTerminal finish) :
    ({k : active | clippedOrbitEndpointPoint A g i f active arcs j finish ∈
      clippedShoreBoundary (A.geometricSideOrbit g i) k.val} : Set (↑active : Type)).ncard = 2 := by
  obtain ⟨n, ⟨other, contact⟩, unique⟩ := (arcs j).existsUnique_neighbor_of_not_terminal atJoint
  have inFace := ((arcs j).endpoint_in_clip_face finish).2
  let k : active := ⟨n, complete n ⟨clippedOrbitEndpointPoint A g i f active arcs j finish, contact, inFace⟩⟩
  have ne : j ≠ k := fun eq => other (congrArg Subtype.val eq).symm
  apply Set.ncard_eq_two.mpr
  refine ⟨j, k, ne, ?_⟩
  ext w
  change clippedOrbitEndpointPoint A g i f active arcs j finish ∈
    clippedShoreBoundary (A.geometricSideOrbit g i) w.val ↔ w ∈ ({j, k} : Set (↑active : Type))
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro onW
    by_cases same : w = j
    · exact Or.inl same
    · exact Or.inr (Subtype.ext (unique w.val ⟨fun eq => same (Subtype.ext eq), onW⟩))
  · intro indices
    rcases indices with eq | eq
    · subst w
      exact ((arcs j).endpoint_in_clip_face finish).1
    · exact eq.symm ▸ contact

include positions distinct outside dim nested last in
/-- A nonempty face has a terminal. At the least active index a
nonterminal end can only meet the next piece, and the next piece
cannot meet both ends. -/
theorem exists_terminal_in_nonempty_clippedOrbitFace
    (complete : ∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩
      range (f.realization (by decide))).Nonempty → n ∈ active)
    (nonempty : active.Nonempty) :
    ∃ (j : active) (finish : Bool), (arcs j).IsTerminal finish := by
  let S := A.geometricSideOrbit g i
  let j : active := ⟨active.min' nonempty, active.min'_mem nonempty⟩
  by_contra! none
  have meetsNext (finish : Bool) : (arcs j).endpoint finish ∈ clippedShoreBoundary S (j.val + 1) := by
    obtain ⟨r, ⟨other, contact⟩, _⟩ := (arcs j).existsUnique_neighbor_of_not_terminal (none j finish)
    have inFace := (arcs j).endpoint_in_clip_face finish
    have lower : j.val ≤ r := active.min'_le r (complete r ⟨_, contact, inFace.2⟩)
    have near := index_separation_of_mem_clippedShoreBoundaries S nested last inFace.1 contact
    have next : r = j.val + 1 := by omega
    exact next ▸ contact
  have unique := (arcs j).shared_points_subsingleton positions distinct outside dim nested last
    (show j.val + 1 ≠ j.val by omega)
  exact (arcs j).endpoint_ne (unique ⟨(arcs j).endpoint_in_clip_face false, meetsNext false⟩
    ⟨(arcs j).endpoint_in_clip_face true, meetsNext true⟩)

include positions distinct outside dim nested last in
set_option maxHeartbeats 2000000 in
/-- If the marked ends of the clipped segments in this face are the
two terminals, their endpoint graph supplies a simple polygonal path. -/
theorem exists_clippedOrbitFacePath_between_terminals
    (complete : ∀ n : ℤ, (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide))).Nonempty → n ∈ active)
    (u w : ClippedOrbitFaceVertex arcs)
    (start : ∃ (j : active) (finish : Bool), (arcs j).IsTerminal finish ∧ clippedOrbitFaceEndpoint arcs j finish = u)
    (ends : ∀ (j : active) (finish : Bool), (arcs j).IsTerminal finish →
      clippedOrbitFaceEndpoint arcs j finish = u ∨ clippedOrbitFaceEndpoint arcs j finish = w) :
    ∃ path : (clippedOrbitFaceGraph arcs).Walk u w, path.IsPath := by
  classical
  let _ : Finite (ClippedOrbitFaceVertex arcs) :=
    Finite.of_surjective (fun b : (↑active : Type) × Bool => clippedOrbitFaceEndpoint arcs b.1 b.2) (fun x => by
      obtain ⟨j, finish, eq⟩ := x.property
      exact ⟨(j, finish), Subtype.ext eq⟩)
  let _ : Fintype (ClippedOrbitFaceVertex arcs) := Fintype.ofFinite _
  unfold clippedOrbitFaceGraph
  refine exists_isPath_of_faceSegment_incidence _ _ _ (pieces_eq_of_same_endpoints arcs positions distinct outside dim nested last) ?_ ?_
  · obtain ⟨j, finish, atEnd, rfl⟩ := start
    change ( {k : active | clippedOrbitFaceEndpoint arcs k false = clippedOrbitFaceEndpoint arcs j finish ∨
      clippedOrbitFaceEndpoint arcs k true = clippedOrbitFaceEndpoint arcs j finish} : Set (↑active : Type)).ncard = 1
    simp_rw [endpoint_iff_mem_clipped]
    exact ncard_faceClips_at_terminal arcs positions distinct outside dim nested last atEnd
  · intro x awayStart awayEnd
    obtain ⟨j, finish, eq⟩ := x.property
    have equal : clippedOrbitFaceEndpoint arcs j finish = x := Subtype.ext eq
    have atJoint : ¬ (arcs j).IsTerminal finish := by
      intro terminal
      exact (ends j finish terminal).elim (fun eq => awayStart (equal.symm.trans eq))
        (fun eq => awayEnd (equal.symm.trans eq))
    subst x
    change Even ( {k : active | clippedOrbitFaceEndpoint arcs k false = clippedOrbitFaceEndpoint arcs j finish ∨
      clippedOrbitFaceEndpoint arcs k true = clippedOrbitFaceEndpoint arcs j finish} : Set (↑active : Type)).ncard
    simp_rw [endpoint_iff_mem_clipped]
    change Even ({k : active | clippedOrbitEndpointPoint A g i f active arcs j finish ∈
      clippedShoreBoundary (A.geometricSideOrbit g i) k.val} : Set (↑active : Type)).ncard
    rw [ncard_faceClips_at_joint arcs complete atJoint]
    decide

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
