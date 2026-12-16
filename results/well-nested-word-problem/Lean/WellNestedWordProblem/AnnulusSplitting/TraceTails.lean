import WellNestedWordProblem.AnnulusSplitting.TraceObstacles
import WellNestedWordProblem.AnnulusSplitting.IntegerCoordinates

/-! A connected periodic track has two integral directions. Outside
a compact obstacle, every component that does not have compact closure
contains the vertices extending in one of these directions. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTraceTails {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable (live : Function.Injective (fun z : ℤ => a^z)) (p : RegularCutEdge v a S → EdgePosition)

local notation "A" => regularCutSide v a S
local notation "s" => cutNormalType v (1 : G) A
local notation "P" => projectivePositions (fun e => cutCoordinate v (1 : G) e (p e))
local notation "Z" => cutGeodesicTrace v (1 : G) p
local notation "coord" => regularCutEdgeIntegerEquiv v a (S := S) live

private theorem joinedIn_mem_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {W : Set X} {x y : X} (joined : JoinedIn W x y) : y ∈ connectedComponentIn W x := by
  let path := joined.somePath
  have rangeSubset : range path ⊆ W := by
    rintro _ ⟨t,rfl⟩
    exact joined.somePath_mem t
  exact (isConnected_range path.continuous).2.subset_connectedComponentIn
    ⟨0,path.source⟩ rangeSubset ⟨1,path.target⟩

/-- Every component outside the compact obstacle with noncompact closure
contains one of the integral tails. Each tail belongs to such a component.
The two components can agree for a general compact obstacle. -/
theorem exists_regular_trace_tail_components
    (cut : FiniteCut (liftedGraph v a) S) (connected : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    let W := Z \ C
    ∃ R : ℤ, 0 ≤ R ∧ ∃ xp ∈ W, ∃ xm ∈ W,
      (∀ (n : ℤ), R ≤ n → ∀ q, (s).realizeVertex P (coord (n,q)) ∈ connectedComponentIn W xp) ∧
      (∀ (n : ℤ), n ≤ -R → ∀ q, (s).realizeVertex P (coord (n,q)) ∈ connectedComponentIn W xm) ∧
      ¬ IsCompact (closure (connectedComponentIn W xp)) ∧
      ¬ IsCompact (closure (connectedComponentIn W xm)) ∧
      (∀ x, ¬ IsCompact (closure (connectedComponentIn W x)) →
        connectedComponentIn W x = connectedComponentIn W xp ∨
          connectedComponentIn W x = connectedComponentIn W xm) ∧
      ∃ L : Set (CosetCover v (1 : G)), IsCompact L ∧ ∀ y ∈ W, y ∉ L →
        ∃ z : ℤ × CutEdge v a S, activeVertex v 1 y (coord z).val.1 ∧
          ((R ≤ z.1 ∧ y ∈ connectedComponentIn W xp) ∨
            (z.1 ≤ -R ∧ y ∈ connectedComponentIn W xm)) := by
  let W := Z \ C
  let point := (s).realizeVertex P
  obtain ⟨F,finiteF,badVertex,badArc⟩ := exists_finite_cut_edges_of_trace_pieces_meeting_compact v 1 p compact
  obtain ⟨R,nonnegative,tails⟩ := exists_regular_midpoint_tails_avoiding v a live cut connected e finiteF
  let q0 := projectRegularCutEdge v a e
  let xp := point (coord (R,q0))
  let xm := point (coord (-R,q0))
  have join {x y : ℤ × CutEdge v a S}
      (sign : (R ≤ x.1 ∧ R ≤ y.1) ∨ (x.1 ≤ -R ∧ y.1 ≤ -R)) :
      coord y ∉ F ∧ JoinedIn W (point (coord x)) (point (coord y)) := by
    obtain ⟨w,avoid⟩ := tails x y sign
    exact ⟨avoid _ w.end_mem_support,joinedIn_trace_sdiff_of_midpoint_walk v 1 p badVertex badArc w avoid⟩
  have posJoin (n : ℤ) (hn : R ≤ n) (q : CutEdge v a S) :
      coord (n,q) ∉ F ∧ JoinedIn W xp (point (coord (n,q))) :=
    join (x := (R,q0)) (y := (n,q)) (Or.inl ⟨le_rfl,hn⟩)
  have negJoin (n : ℤ) (hn : n ≤ -R) (q : CutEdge v a S) :
      coord (n,q) ∉ F ∧ JoinedIn W xm (point (coord (n,q))) :=
    join (x := (-R,q0)) (y := (n,q)) (Or.inr ⟨le_rfl,hn⟩)
  have posMem : xp ∈ W := (posJoin R le_rfl q0).2.source_mem
  have negMem : xm ∈ W := (negJoin (-R) le_rfl q0).2.source_mem
  have posTail (n : ℤ) (hn : R ≤ n) (q : CutEdge v a S) :
      point (coord (n,q)) ∈ connectedComponentIn W xp := joinedIn_mem_connectedComponentIn (posJoin n hn q).2
  have negTail (n : ℤ) (hn : n ≤ -R) (q : CutEdge v a S) :
      point (coord (n,q)) ∈ connectedComponentIn W xm := joinedIn_mem_connectedComponentIn (negJoin n hn q).2
  have noncompact_of_direction (x : CosetCover v (1 : G)) (height : ℕ → ℤ)
      (injective : Function.Injective height)
      (points : ∀ n, point (coord (height n,q0)) ∈ connectedComponentIn W x) :
      ¬ IsCompact (closure (connectedComponentIn W x)) := by
    intro compactClosure
    obtain ⟨F',finiteF',vertices,_⟩ :=
      exists_finite_cut_edges_of_trace_pieces_meeting_compact v 1 p compactClosure
    let sequence (n : ℕ) := coord (height n,q0)
    have injectiveSequence : Function.Injective sequence := fun _ _ h =>
      injective (congrArg Prod.fst ((coord).injective h))
    apply (infinite_range_of_injective injectiveSequence) (finiteF'.subset ?_)
    rintro _ ⟨n,rfl⟩
    exact vertices _ (subset_closure (points n))
  refine ⟨R,nonnegative,xp,posMem,xm,negMem,posTail,negTail,
    noncompact_of_direction xp (fun n => R+n) (by intro i j h; dsimp at h; omega)
      (fun n => posTail (R+n) (by omega) q0),
    noncompact_of_direction xm (fun n => -R-n) (by intro i j h; dsimp at h; omega)
      (fun n => negTail (-R-n) (by omega) q0),?_⟩
  let band : Set (RegularCutEdge v a S) :=
    (coord).symm ⁻¹' {z : ℤ × CutEdge v a S | -R ≤ z.1 ∧ z.1 ≤ R}
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  have finiteBand : band.Finite := (finite_integer_band (-R) R).preimage (coord).symm.injective.injOn
  obtain ⟨L,compactL,verticesL,arcsL⟩ := exists_compact_cover_of_trace_pieces_from_finite_edges v 1 p finiteBand
  have vertexOutside {d : RegularCutEdge v a S} (outside : d ∉ band) :
      d ∉ F ∧ ((R ≤ ((coord).symm d).1 ∧ JoinedIn W xp (point d)) ∨
        (((coord).symm d).1 ≤ -R ∧ JoinedIn W xm (point d))) := by
    let z := (coord).symm d
    have height : R ≤ z.1 ∨ z.1 ≤ -R := by
      change ¬ (-R ≤ z.1 ∧ z.1 ≤ R) at outside
      omega
    have eq : coord (z.1,z.2) = d := (coord).apply_symm_apply d
    rcases height with positive | negative
    · obtain ⟨notBad,joined⟩ := posJoin z.1 positive z.2
      rw [eq] at notBad joined
      exact ⟨notBad,Or.inl ⟨positive,joined⟩⟩
    · obtain ⟨notBad,joined⟩ := negJoin z.1 negative z.2
      rw [eq] at notBad joined
      exact ⟨notBad,Or.inr ⟨negative,joined⟩⟩
  have coversOutside : ∀ y ∈ W, y ∉ L →
      ∃ z : ℤ × CutEdge v a S, activeVertex v 1 y (coord z).val.1 ∧
        ((R ≤ z.1 ∧ y ∈ connectedComponentIn W xp) ∨
          (z.1 ≤ -R ∧ y ∈ connectedComponentIn W xm)) := by
    intro y inside inL
    have inZ : y ∈ Z := inside.1
    rw [cutGeodesicTrace_eq_projective_trace] at inZ
    rcases inZ with ⟨d,rfl⟩ | ⟨g,t,interior,rfl⟩
    · have outside : d ∉ band := fun h => inL (verticesL d h)
      refine ⟨(coord).symm d,?_,(vertexOutside outside).2.imp
        (fun h => ⟨h.1,joinedIn_mem_connectedComponentIn h.2⟩)
        (fun h => ⟨h.1,joinedIn_mem_connectedComponentIn h.2⟩)⟩
      rw [(coord).apply_symm_apply]
      exact realizedVertex_active v 1 p (cutEdgeEnds v 1 A d).1
    · have outside : g.vertex ∉ band := fun h => inL (arcsL g h (mem_range_self t))
      obtain ⟨notBad,approach⟩ := vertexOutside outside
      have along := joinedIn_trace_sdiff_of_cutGerm v 1 p g t (fun r hr => notBad (badArc g r hr))
      refine ⟨(coord).symm g.vertex,?_,approach.imp
        (fun h => ⟨h.1,joinedIn_mem_connectedComponentIn (h.2.trans along)⟩)
        (fun h => ⟨h.1,joinedIn_mem_connectedComponentIn (h.2.trans along)⟩)⟩
      rw [(coord).apply_symm_apply]
      exact realizedArc_active v 1 p g interior (g.property.hasVertex (cutEdgeEnds v 1 A g.vertex).1)
  refine ⟨?_,L,compactL,coversOutside⟩
  intro x notCompact
  by_contra misses
  apply notCompact
  have contained : connectedComponentIn W x ⊆ L := by
    intro y hy
    by_contra core
    obtain ⟨_,_,plus | minus⟩ := coversOutside y (connectedComponentIn_subset W x hy) core
    · exact misses (Or.inl ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq plus.2).symm))
    · exact misses (Or.inr ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq minus.2).symm))
  let _ := t2Space_cover v (1 : G)
  exact compactL.of_isClosed_subset isClosed_closure (closure_minimal contained compactL.isClosed)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_trace_tail_components
