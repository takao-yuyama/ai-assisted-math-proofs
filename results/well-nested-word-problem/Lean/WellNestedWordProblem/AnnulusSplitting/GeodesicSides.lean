import WellNestedWordProblem.AnnulusSplitting.SideCharts

/-! The chart signs give two disjoint open subsets whose union is the
complement of the positioned trace in a two-dimensional cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGeodesicSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}
variable (p : CutEdge v a S → EdgePosition)

/-- The strict positive sign denotes the inside of the cut. -/
def onCutSide (inside : Bool) (r : ℝ) : Prop :=
  if inside then 0 < r else r < 0

/-- A point is on the indicated side when its level in a closed
simplex chart has the required strict sign. -/
def cutGeodesicSide (inside : Bool) : Set (CosetCover v a) :=
  {x | ∃ (c : CutChart v a) (t : c.Param), onCutSide inside (c.level p t) ∧ c.realize t = x}

theorem realize_mem_cutGeodesicSide_iff (inside : Bool) (c : CutChart v a) (t : c.Param) :
    c.realize t ∈ cutGeodesicSide v a p inside ↔ onCutSide inside (c.level p t) := by
  constructor
  · rintro ⟨d,q,h,eq⟩
    have signs := CutChart.level_sign_eq_of_realize_eq p eq
    cases inside
    · exact signs.2.mp h
    · exact signs.1.mp h
  · intro h
    exact ⟨c,t,h,rfl⟩

theorem cutGeodesicSide_subset_compl (inside : Bool) :
    cutGeodesicSide v a p inside ⊆ (cutGeodesicTrace v a p)ᶜ := by
  rintro _ ⟨c,t,side,rfl⟩ hit
  have zero := (c.level_eq_zero_iff p t).mpr hit
  cases inside <;> simp [onCutSide,zero] at side

theorem disjoint_cutGeodesicSides :
    Disjoint (cutGeodesicSide v a p true) (cutGeodesicSide v a p false) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨c,t,side,rfl⟩ other
  have opposite := (realize_mem_cutGeodesicSide_iff v a p false c t).mp other
  exact (show 0 < c.level p t from side).not_gt opposite

theorem compl_cutGeodesicTrace_eq_sides (dim : ∀ F ∈ K.faces, F.card ≤ 3) :
    (cutGeodesicTrace v a p)ᶜ = cutGeodesicSide v a p true ∪ cutGeodesicSide v a p false := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨c,t,rfl⟩ := exists_cutChart_realization v a dim x
    rcases lt_trichotomy (c.level p t) 0 with lt | eq | gt
    · exact Or.inr ((realize_mem_cutGeodesicSide_iff v a p false c t).mpr lt)
    · exact (hx ((c.level_eq_zero_iff p t).mp eq)).elim
    · exact Or.inl ((realize_mem_cutGeodesicSide_iff v a p true c t).mpr gt)
  · exact union_subset (cutGeodesicSide_subset_compl v a p true) (cutGeodesicSide_subset_compl v a p false)

local notation "Vertex" => (V × Geometry.Schreier.Vertex a)
local notation "ChartCode" => (Vertex ⊕ ((Vertex × Vertex) ⊕ CoverCell v a 3))

private def cutChartCode : CutChart v a → ChartCode
  | .vertex x => Sum.inl x
  | .edge (x := x) (y := y) _ => Sum.inr (Sum.inl (x,y))
  | .face f => Sum.inr (Sum.inr f)

omit [Fintype V] in
private theorem cutChartCode_injective : Function.Injective (cutChartCode v a) := by
  intro c d equal
  cases c <;> cases d
  case vertex.vertex => cases equal; rfl
  case edge.edge e e' =>
    have same := Sum.inl.inj (Sum.inr.inj equal)
    cases congrArg Prod.fst same
    cases congrArg Prod.snd same
    rfl
  case face.face => cases equal; rfl
  all_goals cases equal

private theorem finite_cutCharts_at_vertex (x : Vertex) :
    {c : CutChart v a | c.HasVertex x}.Finite := by
  let _ := graphLocallyFinite v a
  let F : Set Vertex := {x}
  let edgesFaces : Set ((Vertex × Vertex) ⊕ CoverCell v a 3) :=
    Sum.inl '' touchingEdges (liftedGraph v a) F ∪ Sum.inr '' touchingFaces v a F
  have small : edgesFaces.Finite :=
    ((touchingEdges_finite (liftedGraph v a) (finite_singleton x)).image _).union
      ((touchingFaces_finite v a (finite_singleton x)).image _)
  have codes : (Sum.inl '' F ∪ Sum.inr '' edgesFaces : Set ChartCode).Finite :=
    ((finite_singleton x).image _).union (small.image _)
  apply codes.of_injOn _ (cutChartCode_injective v a).injOn
  intro c hx
  cases c with
  | vertex y => exact Or.inl ⟨y,(show x = y from hx).symm,rfl⟩
  | @edge y z adj =>
    have touch : (y,z) ∈ touchingEdges (liftedGraph v a) F :=
      ⟨adj,(show x = y ∨ x = z from hx).imp Eq.symm Eq.symm⟩
    exact Or.inr ⟨_,Or.inl ⟨(y,z),touch,rfl⟩,rfl⟩
  | face f => exact Or.inr ⟨_,Or.inr ⟨f,⟨x,rfl,hx⟩,rfl⟩,rfl⟩

/-- A single compact set covers all closed charts incident to a given
finite set of lifted vertices. -/
theorem exists_compact_cover_of_charts_touching_vertices {F : Set Vertex} (finite : F.Finite) :
    ∃ C : Set (CosetCover v a), IsCompact C ∧
      ∀ (c : CutChart v a) {x : Vertex}, x ∈ F → c.HasVertex x → range c.realize ⊆ C := by
  let charts (x : Vertex) := {c : CutChart v a | c.HasVertex x}
  let layer (x : Vertex) := ⋃ c ∈ charts x, range c.realize
  refine ⟨⋃ x ∈ F, layer x, finite.isCompact_biUnion (fun x _ => ?_), fun c x hx has y hy => ?_⟩
  · exact (finite_cutCharts_at_vertex v a x).isCompact_biUnion fun c _ => isCompact_range c.realize.continuous
  · exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨c, has, hy⟩⟩

private theorem isClosed_chart_nonSide (inside : Bool) (c : CutChart v a) :
    IsClosed {t | ¬ onCutSide inside (c.level p t)} := by
  apply isOpen_compl_iff.mp
  cases inside
  · simpa [onCutSide,compl_ofPred] using isOpen_lt (c.continuous_level p) continuous_const
  · simpa [onCutSide,compl_ofPred] using isOpen_lt continuous_const (c.continuous_level p)

/-- Around each lifted vertex, only finitely many closed simplex charts
are needed. Their parts outside the specified side give a closed
obstruction inside the open vertex star. -/
theorem isOpen_cutGeodesicSide (dim : ∀ F ∈ K.faces, F.card ≤ 3) (inside : Bool) :
    IsOpen (cutGeodesicSide v a p inside) := by
  let _ := t2Space_cover v a
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,hi⟩ := exists_positive K x.1
  let u := vertexAt v a x i
  let charts : Set (CutChart v a) := {c | c.HasVertex u}
  let bad (c : CutChart v a) := c.realize '' {t | ¬ onCutSide inside (c.level p t)}
  let exclusion := ⋃ c ∈ charts, bad c
  have closed : IsClosed exclusion :=
    ((finite_cutCharts_at_vertex v a u).isCompact_biUnion fun c _ =>
      (isClosed_chart_nonSide v a p inside c).isCompact.image c.realize.continuous).isClosed
  have x_clear : x ∉ exclusion := by
    intro hit
    obtain ⟨c,_,t,badSign,rfl⟩ := mem_iUnion₂.mp hit
    exact badSign ((realize_mem_cutGeodesicSide_iff v a p inside c t).mp hx)
  have neighborhood : IsOpen ({z | activeVertex v a z u} ∩ exclusionᶜ) :=
    (isOpen_activeVertex v a u).inter closed.isOpen_compl
  refine Filter.mem_of_superset (neighborhood.mem_nhds ⟨activeVertex_at v a hi,x_clear⟩) ?_
  rintro y ⟨active,clear⟩
  obtain ⟨c,t,rfl⟩ := exists_cutChart_realization v a dim y
  apply (realize_mem_cutGeodesicSide_iff v a p inside c t).mpr
  by_contra badSign
  exact clear (mem_iUnion₂.mpr ⟨c,CutChart.hasVertex_of_active active,t,badSign,rfl⟩)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.isOpen_cutGeodesicSide
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.compl_cutGeodesicTrace_eq_sides
