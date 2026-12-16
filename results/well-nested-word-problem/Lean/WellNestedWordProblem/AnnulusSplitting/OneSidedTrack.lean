import WellNestedWordProblem.AnnulusSplitting.CyclicPowerCover
import WellNestedWordProblem.AnnulusSplitting.GlobalMinimum
import WellNestedWordProblem.AnnulusSplitting.SurfaceOrientation
import WNNormalPatternMarkedDescent
import WNNormalPatternOneSided

/-! An exchanged cut in the double cover projects to a finite normal
pattern with no transverse orientation in the original cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusOneSidedTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

omit [Fintype V] in
private theorem image_identityGraphToCoset_triangle {f : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (triangle : f ∈ liftedTriangles v 1) :
    identityGraphToCoset v a '' f ∈ liftedTriangles v a := by
  rcases triangle with ⟨x,y,z,base,xy,yz,zx,rfl⟩
  let π := identityGraphToCoset v a
  exact ⟨π x,π y,π z,base,π.map_adj xy,π.map_adj yz,π.map_adj zx,by simp [π]⟩

omit [Fintype V] in
private theorem midpointGraph_preconnected_of_regular {S : Set (V × Geometry.Schreier.Vertex a)}
    (connected : (regularMidpointGraph v a S).Preconnected) : (midpointGraph v a S).Preconnected := by
  let π := identityGraphToCoset v a
  let f : regularMidpointGraph v a S →g midpointGraph v a S :=
    { toFun := projectRegularCutEdge v a
      map_rel' := fun {p q} adj => by
        rcases adj with ⟨same,edge,face⟩ | ⟨same,edge,face⟩
        · exact Or.inl ⟨congrArg π same,π.map_adj edge,
            by simpa only [projectRegularCutEdge, Set.image_insert_eq, Set.image_singleton] using
              image_identityGraphToCoset_triangle v a face⟩
        · exact Or.inr ⟨congrArg π same,π.map_adj edge,
            by simpa only [projectRegularCutEdge, Set.image_insert_eq, Set.image_singleton] using
              image_identityGraphToCoset_triangle v a face⟩ }
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨p,hp⟩ := identityGraphToCoset_surjective v a q.val.1
    have edge : (liftedGraph v a).Adj (π p) q.val.2 := hp.symm ▸ q.property.1
    obtain ⟨r,pr,hr⟩ := identityGraphToCoset_lift v a edge
    have inside : π p ∈ S := hp.symm ▸ q.property.2.1
    have outside : π r ∉ S := hr.symm ▸ q.property.2.2
    exact ⟨⟨(p,r),pr,inside,outside⟩,Subtype.ext (Prod.ext hp hr)⟩
  intro q q'
  obtain ⟨p,rfl⟩ := onto q
  obtain ⟨p',rfl⟩ := onto q'
  exact (connected p p').map f

abbrev doubleDeckVertex (x : V × Geometry.Schreier.Vertex (a^2)) : V × Geometry.Schreier.Vertex (a^2) :=
  (x.1, Geometry.Schreier.powerDeck a (a^2) 2 rfl x.2)

variable {S : Set (V × Geometry.Schreier.Vertex (a^2))}

private def exchangedCutEdge (swap : doubleDeckVertex a ⁻¹' S = Sᶜ) (p : CutEdge v (a^2) S) :
    CutEdge v (a^2) S :=
  let δ := Geometry.Schreier.powerDeck a (a^2) 2 rfl
  have adj : (liftedGraph v (a^2)).Adj (doubleDeckVertex a p.val.1) (doubleDeckVertex a p.val.2) :=
    ⟨p.property.1.1,(Geometry.Schreier.powerDeck_rightTranslate (show a^2 = a^2 from rfl) _ _).symm.trans
      (congrArg δ p.property.1.2)⟩
  ⟨(doubleDeckVertex a p.val.2,doubleDeckVertex a p.val.1),adj.symm,
    (Set.ext_iff.mp swap p.val.2).mpr p.property.2.2,
    fun h => (Set.ext_iff.mp swap p.val.1).mp h p.property.2.1⟩

private noncomputable abbrev doubleProjection :=
  sheetIncidenceCover (powerCosetToCoset a 2) (powerCosetToCoset_equivariant a 2) v

omit [Fintype V] in
private theorem exchangedCutEdge_base (swap : doubleDeckVertex a ⁻¹' S = Sᶜ) (p : CutEdge v (a^2) S) :
    (cutEdgeCell v (a^2) S (exchangedCutEdge v a swap p)).base = (cutEdgeCell v (a^2) S p).base :=
  Subtype.ext (Finset.pair_comm _ _)

omit [Fintype V] in
private theorem exchangedCutEdge_same_projection (swap : doubleDeckVertex a ⁻¹' S = Sᶜ)
    (p : CutEdge v (a^2) S) :
    (doubleProjection v a).edge (cutEdgeCell v (a^2) S (exchangedCutEdge v a swap p)) =
      (doubleProjection v a).edge (cutEdgeCell v (a^2) S p) := by
  have left := (cutEdgeEnds v (a^2) S p).1
  have right := (cutEdgeEnds v (a^2) S (exchangedCutEdge v a swap p)).2
  have base : ((doubleProjection v a).edge (cutEdgeCell v (a^2) S (exchangedCutEdge v a swap p))).base =
      ((doubleProjection v a).edge (cutEdgeCell v (a^2) S p)).base :=
    exchangedCutEdge_base v a swap p
  apply eq_of_base_and_sheet base right.member left.member
  exact (congrArg (powerCosetToCoset a 2) right.sheet).trans
    ((Geometry.Schreier.powerDeck_quotientOfPower (show a^2 = a^2 from rfl) p.val.1.2).trans
      (congrArg (powerCosetToCoset a 2) left.sheet).symm)

omit [Fintype V] in
private theorem cutEdge_fibre_saturated (swap : doubleDeckVertex a ⁻¹' S = Sᶜ) :
    ∀ e, (doubleProjection v a).edge e ∈ Set.range ((doubleProjection v a).edge ∘ cutEdgeCell v (a^2) S) →
      e ∈ Set.range (cutEdgeCell v (a^2) S) := by
  rintro e ⟨p,hit⟩
  let c := cutEdgeCell v (a^2) S p
  have left := (cutEdgeEnds v (a^2) S p).1
  have projected : ((doubleProjection v a).edge c).HasVertex (p.val.1.1, powerCosetToCoset a 2 p.val.1.2) :=
    ⟨left.member,congrArg (powerCosetToCoset a 2) left.sheet⟩
  have atE : ((doubleProjection v a).edge e).HasVertex (p.val.1.1, powerCosetToCoset a 2 p.val.1.2) :=
    hit ▸ projected
  have base : c.base = e.base := congrArg (fun w : CoverCell v a 2 => w.base) hit
  obtain ⟨k,hk,shift⟩ := Geometry.Schreier.quotientOfPower_fiber_orbit (show a^2 = a^2 from rfl)
    (show (0 : ℕ) < 2 by decide) atE.sheet.symm
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [pow_zero, Equiv.Perm.one_apply] at shift
    exact ⟨p,eq_of_base_and_sheet base left.member atE.member (left.sheet.trans shift)⟩
  · simp only [pow_one] at shift
    let p' := exchangedCutEdge v a swap p
    have right := (cutEdgeEnds v (a^2) S p').2
    exact ⟨p',eq_of_base_and_sheet ((exchangedCutEdge_base v a swap p).trans base)
      right.member atE.member (right.sheet.trans shift)⟩

omit [Fintype V] in
/-- A tight cut exchanged by the generator of the double cover gives
a connected noncoorientable normal type whose markers are projected
crossing edges of the cut. -/
theorem exists_noncoorientable_normalType_with_support_of_exchanged_cut
    (swap : doubleDeckVertex a ⁻¹' S = Sᶜ) (cut : FiniteCut (liftedGraph v (a^2)) S)
    (connected : (liftedGraph v (a^2)).Preconnected)
    (regular : (regularMidpointGraph v (a^2) S).Preconnected) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)),
      s.Noncoorientable ∧ Function.Injective s.edge ∧ s.arcGraph.Preconnected ∧
      ∀ i, ∃ e : CutEdge v (a^2) S, s.edge i =
        (sheetIncidenceCover (powerCosetToCoset a 2) (powerCosetToCoset_equivariant a 2) v).edge
          (cutEdgeCell v (a^2) S e) := by
  classical
  let s := cutNormalType v (a^2) S
  let π := doubleProjection v a
  let Q := Set.range (π.edge ∘ s.edge)
  have uniqueOther (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex (a^2))) s.edge) (p : CutEdge v (a^2) S)
      (incident : (s.edge p).Incidence g.face) (different : p ≠ g.vertex) : p = (s.other g).vertex :=
    cutEdge_unique_other v (a^2) S g.property incident (s.other_incidence g) different
      (fun eq => s.other_edge g (congrArg s.edge eq))
  obtain ⟨t,edgeVal,germs⟩ := π.exists_descended_pattern s (cutEdge_fibre_saturated v a swap)
    (fun _ _ h => exists_incident_preimage (powerCosetToCoset a 2) (powerCosetToCoset_equivariant a 2) h)
    uniqueOther
  let image (p : CutEdge v (a^2) S) : Q := ⟨π.edge (s.edge p),p,rfl⟩
  have base (p : CutEdge v (a^2) S) : (t.edge (image p)).base = (s.edge p).base :=
    congrArg (fun e : CoverCell v a 2 => e.base) (edgeVal (image p))
  have pullback (sign : Q → V → ℤ) (orient : t.Coorientation sign) :
      s.Coorientation (fun p => sign (image p)) := by
    refine ⟨?_,?_,?_⟩
    · intro p i h
      exact orient.unit (image p) (by rwa [base])
    · intro p i j hi hj different
      exact orient.reverse (image p) (by rwa [base]) (by rwa [base]) different
    · intro g i hi hj
      obtain ⟨h,start,stop⟩ := germs g
      have first : h.vertex = image g.vertex := Subtype.ext start
      have last : (t.other h).vertex = image (s.other g).vertex := Subtype.ext stop
      have agrees := orient.across h (by rwa [first,base]) (by rwa [last,base])
      simpa only [first,last] using agrees
  have joined := preconnected_arcGraph_of_cut_numbering (s := s) (Equiv.refl _) (fun _ => rfl)
    (midpointGraph_preconnected_of_regular v (a^2) regular)
  obtain ⟨x,hx⟩ := cut.leftInfinite.nonempty
  obtain ⟨y,hy⟩ := cut.rightInfinite.nonempty
  obtain ⟨path⟩ := connected x y
  obtain ⟨⟨⟨u,w⟩,edge⟩,_,hu,hw⟩ := path.exists_boundary_dart S hx hy
  let p : CutEdge v (a^2) S := ⟨(u,w),edge,hu,hw⟩
  let p' := exchangedCutEdge v a swap p
  have same : image p = image p' := (Subtype.ext (exchangedCutEdge_same_projection v a swap p)).symm
  have left := (cutEdgeEnds v (a^2) S p).1
  have right : (cutEdgeCell v (a^2) S p').HasVertex (doubleDeckVertex a p.val.1) :=
    (cutEdgeEnds v (a^2) S p').2
  have moved : doubleDeckVertex a p.val.1 ∉ S := p'.property.2.2
  have opposite : cutEndpointSign v (a^2) S p' p.val.1.1 = -cutEndpointSign v (a^2) S p p.val.1.1 := by
    rw [cutEndpointSign_at v (a^2) S left]
    change cutEndpointSign v (a^2) S p' (doubleDeckVertex a p.val.1).1 = _
    rw [cutEndpointSign_at v (a^2) S right]
    norm_num [cutValue,moved,p.property.2.1]
  have bad := s.noncoorientable_of_opposite_lifts image pullback joined
    (cutNormalType_coorientation v (a^2) S) left.member right.member same opposite
  let _ : Finite (CutEdge v (a^2) S) := cut.finite_crossingEdges.to_subtype
  let _ : Fintype Q := Fintype.ofFinite Q
  let e := (Fintype.equivFin Q).symm
  have injective : Function.Injective t.edge := by
    intro u w same
    exact Subtype.ext ((edgeVal u).symm.trans (same.trans (edgeVal w)))
  let projectArcs : s.arcGraph →g t.arcGraph :=
    ⟨image, fun {u w} ⟨g, first, last⟩ => by
      obtain ⟨h, start, stop⟩ := germs g
      exact ⟨h, (Subtype.ext start).trans (congrArg image first),
        (Subtype.ext stop).trans (congrArg image last)⟩⟩
  have onto : Function.Surjective projectArcs := by
    intro u
    obtain ⟨p, hp⟩ := u.property
    exact ⟨p, Subtype.ext hp⟩
  refine ⟨_, t.reindex e, (t.noncoorientable_reindex_iff e).mpr bad, injective.comp e.injective,
    (t.preconnected_reindex_iff e).mpr (joined.map projectArcs onto), ?_⟩
  intro i
  obtain ⟨p, hp⟩ := (e i).property
  exact ⟨p, (edgeVal (e i)).trans hp.symm⟩

omit [Fintype V] in
theorem exists_noncoorientable_normalType_of_exchanged_cut
    (swap : doubleDeckVertex a ⁻¹' S = Sᶜ) (cut : FiniteCut (liftedGraph v (a^2)) S)
    (connected : (liftedGraph v (a^2)).Preconnected)
    (regular : (regularMidpointGraph v (a^2) S).Preconnected) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)),
      s.Noncoorientable ∧ Function.Injective s.edge := by
  obtain ⟨n, s, bad, injective, _, _⟩ :=
    exists_noncoorientable_normalType_with_support_of_exchanged_cut v a swap cut connected regular
  exact ⟨n, s, bad, injective⟩

theorem exists_noncoorientable_embeddedInFaces_of_exchanged_cut
    (swap : doubleDeckVertex a ⁻¹' S = Sᶜ) (cut : FiniteCut (liftedGraph v (a^2)) S)
    (connected : (liftedGraph v (a^2)).Preconnected)
    (regular : (regularMidpointGraph v (a^2) S).Preconnected) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (p : Positions n),
      s.Noncoorientable ∧ EmbeddedInFaces s p := by
  obtain ⟨n,s,bad,injective⟩ := exists_noncoorientable_normalType_of_exchanged_cut v a swap cut connected regular
  let p : Positions n := fun _ => ⟨1/2,by norm_num,by norm_num⟩
  exact ⟨n,s,p,bad,embeddedInFaces_of_edge_injective p injective⟩

/-- Once one infinite cyclic cover has a noncoorientable pattern, there
is a connected pattern of least complexity over all infinite cyclic covers. -/
theorem exists_noncoorientable_minimizer_across_cyclic_covers
    (witness : ∃ (a : G) (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)),
      Function.Injective (fun j : ℤ => a^j) ∧ s.Noncoorientable) :
    ∃ (a : G) (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (p : Positions n),
      Function.Injective (fun j : ℤ => a^j) ∧ s.Noncoorientable ∧ s.arcGraph.Preconnected ∧
      (∀ (c : G) (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin k)),
        Function.Injective (fun j : ℤ => c^j) → r.Noncoorientable → n ≤ k) ∧
      ∀ (c : G) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin n)) q,
        Function.Injective (fun j : ℤ => c^j) → r.Noncoorientable →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c)).project r) q := by
  let eligible : Set G := {c | Function.Injective (fun j : ℤ => c^j) ∧
    ∃ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin k)), r.Noncoorientable}
  obtain ⟨a,n,s,live,bad⟩ := witness
  have nonempty : eligible.Nonempty := ⟨a,live,n,s,bad⟩
  obtain ⟨c,k,r,p,ok,least,shortest⟩ := exists_hyperbolic_minimizer_across_cyclic_covers v eligible
    nonempty (fun _ _ r => r.Noncoorientable)
    (fun u => exists_noncoorientable_hyperbolic_minimizer u.property.2)
  refine ⟨c.val,k,r,p,c.property.1,ok,NormalType.preconnected_of_minimal_noncoorientable_weight ok
    (least c),?_,?_⟩
  · intro d n' s' hd hs
    exact least ⟨d,hd,n',s',hs⟩ n' s' hs
  · intro d s' q hd hs
    exact shortest ⟨d,hd,k,s',hs⟩ s' q hs

end WellNestedWordProblem.AnnulusSplitting.Tracks

namespace WellNestedWordProblem.Classification

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks
open WellNestedWordProblem.AnnulusSplitting.Presentation WellNestedWordProblem.Geometry.NormalPattern
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)
open WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusOneSidedTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {ev : T → G}
variable (v : Voltage K G) (m : Marking ev) (a : G)

/-- In the orientation-reversing surface case the original cyclic
cover contains a connected normal type minimizing weight and then length
among all its noncoorientable finite normal types. -/
theorem exists_surface_type_noncoorientable_minimizer
    [SimplyConnectedSpace (RegularCover v)] (oneEnded : OneEnded ev)
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (live : Function.Injective (fun j : ℤ => a^j))
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    (one : ¬ Nontrivial (Schreier.graph m a).end)
    (somePower : ∃ k : ℕ, 0 < k ∧ Nontrivial (Schreier.graph m (a^k)).end) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Schreier.Vertex a)) (Fin n)) (p : Positions n),
      s.Noncoorientable ∧ s.arcGraph.Preconnected ∧
      (∀ (k : ℕ) (r : NormalType (LiftIncidence v (Schreier.Vertex a)) (Fin k)), r.Noncoorientable → n ≤ k) ∧
      ∀ (r : NormalType (LiftIncidence v (Schreier.Vertex a)) (Fin n)) q, r.Noncoorientable →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Schreier.Vertex a)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Schreier.Vertex a)).project r) q := by
  obtain ⟨S,_,_,cut,swap,regular,_,_,_,_⟩ := exists_surface_type_track_with_exchanged_sides m a v
    oneEnded connected loops live noThree one somePower
  obtain ⟨k,r,hr,_⟩ := exists_noncoorientable_normalType_of_exchanged_cut v a swap cut
    (liftedGraph_preconnected v (a^2) m connected loops) regular
  obtain ⟨n,s,p,bad,least,shortest⟩ := exists_noncoorientable_hyperbolic_minimizer ⟨k,r,hr⟩
  exact ⟨n,s,p,bad,NormalType.preconnected_of_minimal_noncoorientable_weight bad least,least,shortest⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_normalType_of_exchanged_cut
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_normalType_with_support_of_exchanged_cut
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_embeddedInFaces_of_exchanged_cut
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_noncoorientable_minimizer_across_cyclic_covers
#print axioms WellNestedWordProblem.Classification.exists_surface_type_noncoorientable_minimizer
