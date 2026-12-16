import WellNestedWordProblem.AnnulusSplitting.SquarePatternCut
import WellNestedWordProblem.AnnulusSplitting.ReversingMinimum

/-! Lifting the positions of a one-sided pattern doubles its hyperbolic
length. The square cut therefore gives a test for the shortest-cut problem. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron WellNestedWordProblem.GraphEnds
open WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSquarePatternLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G P : Type} [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

local notation "down" => powerCellProjection v a 2
local notation "π" => sheetIncidenceCover (powerCosetToCoset a 2) (powerCosetToCoset_equivariant a 2) v

namespace SquarePatternCut

variable {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P} (C : SquarePatternCut s)

local notation "r" => cutNormalType v (a ^ 2) C.shore
local notation "Γ" => Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge
local notation "Γ₂" => Germ (LiftIncidence v (Geometry.Schreier.Vertex (a ^ 2)))
  (NormalType.edge (cutNormalType v (a ^ 2) C.shore))

private def marker (e : CutEdge v (a ^ 2) C.shore) : P :=
  ((C.support _).mp ⟨e, rfl⟩).choose

private theorem marker_edge (e : CutEdge v (a ^ 2) C.shore) : s.edge (C.marker e) = down ((r).edge e) :=
  ((C.support _).mp ⟨e, rfl⟩).choose_spec

private def mapGerm (g : Γ₂) : Γ :=
  ⟨(C.marker g.vertex, down g.face), (C.marker_edge g.vertex).symm ▸ (π).incidence g.property⟩

private theorem mapGerm_other (injective : Function.Injective s.edge) (g : Γ₂) :
    C.mapGerm ((r).other g) = s.other (C.mapGerm g) := by
  have face : (C.mapGerm ((r).other g)).face = (C.mapGerm g).face := congrArg down ((r).other_face g)
  rcases unique_arc_in_face_of_edge_injective injective face with same | mate
  · have marks := congrArg (s.edge ∘ Germ.vertex) same
    change s.edge (C.marker ((r).other g).vertex) = s.edge (C.marker g.vertex) at marks
    rw [C.marker_edge, C.marker_edge] at marks
    exact ((r).other_edge g ((π).edge_injective g.face ((r).other_incidence g) g.property marks)).elim
  · exact mate

private def germEquiv (injective : Function.Injective s.edge) :
    Γ₂ ≃ Σ g : Γ, {d : CoverCell v (a ^ 2) 2 // down d = s.edge g.vertex} := by
  let encode (g : Γ₂) : Σ h : Γ, {d : CoverCell v (a ^ 2) 2 // down d = s.edge h.vertex} :=
    ⟨C.mapGerm g, (r).edge g.vertex, (C.marker_edge _).symm⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro g h equal
    have cell : (r).edge g.vertex = (r).edge h.vertex :=
      congrArg (fun d : Σ j : Γ, {e : CoverCell v (a ^ 2) 2 // down e = s.edge j.vertex} => d.2.val) equal
    have edge : g.vertex = h.vertex := cutEdgeCell_injective C.shore cell
    have face : down g.face = down h.face :=
      congrArg (Germ.face ∘ Sigma.fst) equal
    have h_inc : ((r).edge g.vertex).Incidence h.face := edge.symm ▸ h.property
    have star := ((π).star_bijective ((r).edge g.vertex)).injective
      (a₁ := ⟨g.face, g.property⟩) (a₂ := ⟨h.face, h_inc⟩) (Subtype.ext face)
    exact Subtype.ext (Prod.ext edge (congrArg Subtype.val star))
  · rintro ⟨g, d, maps⟩
    obtain ⟨e, cell⟩ := (C.support d).mpr ⟨g.vertex, maps.symm⟩
    change (r).edge e = d at cell
    have projected : down ((r).edge e) = s.edge g.vertex := cell ▸ maps
    have incident : (down ((r).edge e)).Incidence g.face := projected.symm ▸ g.property
    obtain ⟨⟨f, inF⟩, star⟩ := ((π).star_bijective ((r).edge e)).surjective ⟨g.face, incident⟩
    let h : Γ₂ := ⟨(e, f), inF⟩
    have marker := injective ((C.marker_edge e).trans projected)
    have same : C.mapGerm h = g := Subtype.ext (Prod.ext marker (congrArg Subtype.val star))
    refine ⟨h, ?_⟩
    change (⟨C.mapGerm h, (r).edge e, _⟩ :
      Σ j : Γ, {c : CoverCell v (a ^ 2) 2 // down c = s.edge j.vertex}) = ⟨g, d, maps⟩
    apply Sigma.ext same
    cases same
    exact heq_of_eq (Subtype.ext cell)

/-- Assign each crossing the canonical coordinate of its projected marker. -/
def liftPositions (p : P → EdgePosition) (e : CutEdge v (a ^ 2) C.shore) : EdgePosition :=
  cutCoordinate v (a ^ 2) e (p (C.marker e))

variable [Fintype V] [Finite P]

/-- The positioned cut has double the length of the normal pattern below. -/
theorem length (injective : Function.Injective s.edge) (live : Function.Injective (fun j : ℤ => a ^ j))
    (p : P → EdgePosition) :
    let _ := (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs s
    cutTotalLength v (a ^ 2) C.finiteCut (C.liftPositions p) =
      2 * s.totalLength (liftedHyperbolicCost v a) p := by
  dsimp only
  classical
  let _ : Finite (CutEdge v (a ^ 2) C.shore) := C.finiteCut.finite_crossingEdges.to_subtype
  let _ := (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex (a ^ 2))).finite_germs r
  let _ := (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs s
  let _ : Fintype Γ₂ := Fintype.ofFinite Γ₂
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ (g : Γ) := finite_squareEdgeFiber (s.edge g.vertex)
  let _ (g : Γ) : Fintype {d : CoverCell v (a ^ 2) 2 // down d = s.edge g.vertex} := Fintype.ofFinite _
  let p₂ (e : CutEdge v (a ^ 2) C.shore) := p (C.marker e)
  let L := s.germLength (liftedHyperbolicCost v a) p
  let L₂ := (r).germLength (liftedHyperbolicCost v (a ^ 2)) p₂
  have coord : (fun e => cutCoordinate v (a ^ 2) e (C.liftPositions p e)) = p₂ := by
    funext e
    exact cutCoordinate_cutCoordinate v (a ^ 2) e (p (C.marker e))
  change (r).totalLength (liftedHyperbolicCost v (a ^ 2)) _ = _
  rw [coord]
  have localLength (g : Γ₂) : L₂ g = L (C.mapGerm g) := by
    have mate : C.marker ((r).other g).vertex = (s.other (C.mapGerm g)).vertex :=
      congrArg Germ.vertex (C.mapGerm_other injective g)
    have first := congrArg LiftedCell.base (C.marker_edge g.vertex)
    have second := congrArg LiftedCell.base (C.marker_edge ((r).other g).vertex)
    change hyperbolicCost K g.face.base ((r).edge g.vertex).base ((r).edge ((r).other g).vertex).base
        (p (C.marker g.vertex), p (C.marker ((r).other g).vertex)) =
      hyperbolicCost K g.face.base (s.edge (C.marker g.vertex)).base (s.edge (s.other (C.mapGerm g)).vertex).base
        (p (C.marker g.vertex), p (s.other (C.mapGerm g)).vertex)
    rw [← mate, first, second]
    rfl
  have sums : (∑ g : Γ₂, L₂ g) = ∑ g : (Σ h : Γ, {d : CoverCell v (a ^ 2) 2 // down d = s.edge h.vertex}), L g.1 :=
    Fintype.sum_equiv (C.germEquiv injective) _ _ localLength
  have two (g : Γ) : Fintype.card {d : CoverCell v (a ^ 2) 2 // down d = s.edge g.vertex} = 2 :=
    (Nat.card_eq_fintype_card).symm.trans
      (natCard_powerCellFiber v a 2 (by decide : 0 < 2) (s.edge g.vertex) (by decide) live)
  change (∑ g : Γ₂, L₂ g) / 2 = 2 * ((∑ g : Γ, L g) / 2)
  rw [sums, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, two, two_nsmul, Finset.sum_add_distrib]
  ring

end SquarePatternCut

variable [Fintype V]

/-- The square of the globally least one-sided type admits a test cut
of exactly double weight and length. -/
theorem MinimalOneSidedNormalType.exists_doubled_cut (M : MinimalOneSidedNormalType v)
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    [Infinite (V × Geometry.Schreier.Vertex (M.period ^ 2))]
    (connected : (liftedGraph v (1 : G)).Preconnected) (base : V × Geometry.Schreier.Vertex (1 : G)) :
    ∃ (S : Set (V × Geometry.Schreier.Vertex (M.period ^ 2)))
      (cut : FiniteCut (liftedGraph v (M.period ^ 2)) S)
      (p : CutEdge v (M.period ^ 2) S → EdgePosition),
      (crossingEdges (liftedGraph v (M.period ^ 2)) S).ncard = 2 * M.weight ∧
      cutTotalLength v (M.period ^ 2) cut p = 2 * M.hyperbolicLength := by
  obtain ⟨C⟩ := nonempty_squarePatternCut_of_noncoorientable connected base M.pattern M.noncoorientable M.edge_injective
  have length := C.length M.edge_injective M.live M.positions
  refine ⟨C.shore, C.finiteCut, C.liftPositions M.positions, by simpa using C.weight M.edge_injective M.live, ?_⟩
  rw [length]
  congr 1
  let _ := (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex M.period)).finite_germs M.pattern
  exact ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex M.period)).project_totalLength
    M.pattern (hyperbolicCost K) M.positions).symm

theorem MinimalOneSidedNormalType.shortestCut_bound (M : MinimalOneSidedNormalType v)
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    [Infinite (V × Geometry.Schreier.Vertex (M.period ^ 2))]
    (connected : (liftedGraph v (1 : G)).Preconnected) (base : V × Geometry.Schreier.Vertex (1 : G))
    {S : Set (V × Geometry.Schreier.Vertex (M.period ^ 2))} (c : ShortestCut v (M.period ^ 2) S) :
    (crossingEdges (liftedGraph v (M.period ^ 2)) S).ncard ≤ 2 * M.weight ∧
    ((crossingEdges (liftedGraph v (M.period ^ 2)) S).ncard = 2 * M.weight →
      cutTotalLength v (M.period ^ 2) c.cut c.positions ≤ 2 * M.hyperbolicLength) := by
  obtain ⟨T, cut, p, weight, length⟩ := M.exists_doubled_cut connected base
  refine ⟨(c.weight T cut).trans_eq weight, fun same => ?_⟩
  exact (c.shortest T cut p (weight.trans same.symm)).trans_eq length

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.SquarePatternCut.length
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.MinimalOneSidedNormalType.exists_doubled_cut
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.MinimalOneSidedNormalType.shortestCut_bound
