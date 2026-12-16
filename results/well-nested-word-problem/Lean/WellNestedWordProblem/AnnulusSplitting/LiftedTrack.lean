import WellNestedWordProblem.AnnulusSplitting.ConnectedTrack
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! A lift of the midpoint track cannot be finite: the signed crossings
of one lifted component give a potential with an infinite level on
either side. The cyclic deck action on that lifted component therefore
has a nontrivial stabilizer. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation MullerSchupp.CenterGeometry
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLiftedTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

omit [Fintype V] in
/-- The inverse image of a side of the cut in the identity-subgroup cover. -/
def regularCutSide (S : Set (V × Geometry.Schreier.Vertex a)) : Set (V × Geometry.Schreier.Vertex (1 : G)) :=
  identityGraphToCoset v a ⁻¹' S

omit [Fintype V] in
abbrev RegularCutEdge (S : Set (V × Geometry.Schreier.Vertex a)) := CutEdge v (1 : G) (regularCutSide v a S)

omit [Fintype V] in
abbrev regularMidpointGraph (S : Set (V × Geometry.Schreier.Vertex a)) :=
  midpointGraph v (1 : G) (regularCutSide v a S)

/-- Every lifted component of the track has infinitely many crossed
edges. A finite one would separate two infinite levels of its integer
potential in the one-ended regular cover. -/
theorem infinite_regular_midpoint_component
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (inside : ((liftedGraph v a).induce S).Preconnected)
    (outside : ((liftedGraph v a).induce Sᶜ).Preconnected)
    (C : (regularMidpointGraph v a S).ConnectedComponent) : C.supp.Infinite := by
  classical
  refine C.ind ?_
  intro e
  let π := identityGraphToCoset v a
  let S₀ := regularCutSide v a S
  let B := (regularMidpointGraph v a S).connectedComponentMk e
  let A := componentCrossingEdges B
  let c := componentCocycle v (1 : G) B
  let _ := graphLocallyFinite v (1 : G)
  obtain ⟨h,along⟩ := exists_potential_of_zero_periods connected e.val.1 c.value
    (fun p => c.walkIntegral_loop p)
  have left_in : e.val.1 ∈ S₀ := e.property.2.1
  have right_out : e.val.2 ∉ S₀ := e.property.2.2
  have named : e.val ∈ A := (mem_componentCrossingEdges_iff B e).mpr rfl
  have distinct : h e.val.1 ≠ h e.val.2 := by
    have value := along e.property.1
    change selectedCrossing S₀ A e.val.1 e.val.2 = _ at value
    have minus_one : selectedCrossing S₀ A e.val.1 e.val.2 = -1 := by
      simp [selectedCrossing,left_in,right_out,named]
    rw [minus_one] at value
    omega
  have constant {x y : V × Geometry.Schreier.Vertex (1 : G)} (adj : (liftedGraph v 1).Adj x y)
      (same : π x ∈ S ↔ π y ∈ S) : h x = h y := by
    change x ∈ S₀ ↔ y ∈ S₀ at same
    have value := along adj
    change selectedCrossing S₀ A x y = _ at value
    have zero : selectedCrossing S₀ A x y = 0 := by
      by_cases hx : x ∈ S₀
      · simp [selectedCrossing,hx,same.mp hx]
      · simp [selectedCrossing,hx,mt same.mpr hx]
    rw [zero] at value
    omega
  let U : Set (V × Geometry.Schreier.Vertex (1 : G)) := {x | h x = h e.val.1}
  have leftInf : U.Infinite := infinite_level_of_constant_on_side π (identityGraphToCoset_lift v a)
    cut.leftInfinite inside h left_in (fun adj hx hy => constant adj (iff_of_true hx hy))
  have rightInf : {x | h x = h e.val.2}.Infinite :=
    infinite_level_of_constant_on_side π (identityGraphToCoset_lift v a) cut.rightInfinite outside h
      right_out (fun adj hx hy => constant adj (iff_of_false hx hy))
  have complementInf : Uᶜ.Infinite := rightInf.mono (fun x (hr : h x = h e.val.2) (hl : h x = h e.val.1) =>
    distinct (hl.symm.trans hr))
  intro finite
  have finiteA : A.Finite := finite.image Subtype.val
  have finiteFrontier : (frontier (liftedGraph v (1 : G)) U).Finite := by
    apply ((finiteA.image Prod.fst).union (finiteA.image Prod.snd)).subset
    rintro x ⟨y,adj,cross⟩
    by_cases xy : (x,y) ∈ A
    · exact Or.inl ⟨(x,y),xy,rfl⟩
    by_cases yx : (y,x) ∈ A
    · exact Or.inr ⟨(y,x),yx,rfl⟩
    have value := along adj
    change selectedCrossing S₀ A x y = _ at value
    simp [selectedCrossing,xy,yx] at value
    have same : h x = h y := by omega
    exact (cross (show h x = h e.val.1 ↔ h y = h e.val.1 by rw [same])).elim
  obtain ⟨p,q,ne⟩ := (nontrivial_end_of_finite_cut connected ⟨leftInf,complementInf,finiteFrontier⟩).exists_pair_ne
  exact ne (oneEnd.elim p q)

omit [Fintype V] in
/-- Deck translation preserves the lifted triangles in the regular cover. -/
theorem translate_liftedTriangle (g : G) {x y z : V × Geometry.Schreier.Vertex (1 : G)}
    (face : ({x,y,z} : Set (V × Geometry.Schreier.Vertex (1 : G))) ∈ liftedTriangles v 1) :
    ({translateVertex g x,translateVertex g y,translateVertex g z} : Set _) ∈ liftedTriangles v 1 := by
  obtain ⟨i,j,k,cell,ij,jk,ki,same⟩ := face
  refine ⟨translateVertex g i,translateVertex g j,translateVertex g k,cell,
    translateVertex_adj g ij,translateVertex_adj g jk,translateVertex_adj g ki,?_⟩
  simpa only [Set.image_insert_eq,Set.image_singleton] using congrArg (Set.image (translateVertex g)) same

omit [Fintype V] in
/-- An integral power of the cyclic generator acts on the lifted midpoint graph. -/
def translateRegularMidpointGraph (S : Set (V × Geometry.Schreier.Vertex a)) (k : ℤ) :
    regularMidpointGraph v a S →g regularMidpointGraph v a S where
  toFun e :=
    ⟨(translateVertex (a ^ k) e.val.1,translateVertex (a ^ k) e.val.2),
      translateVertex_adj _ e.property.1,
      by
        change identityGraphToCoset v a (translateVertex (a ^ k) e.val.1) ∈ S
        rw [project_translate]
        exact e.property.2.1,
      by
        change identityGraphToCoset v a (translateVertex (a ^ k) e.val.2) ∉ S
        rw [project_translate]
        exact e.property.2.2⟩
  map_rel' adj := adj.elim
    (fun ⟨same,e,tri⟩ => Or.inl ⟨congrArg (translateVertex (a ^ k)) same,
      translateVertex_adj _ e,translate_liftedTriangle v _ tri⟩)
    (fun ⟨same,e,tri⟩ => Or.inr ⟨congrArg (translateVertex (a ^ k)) same,
      translateVertex_adj _ e,translate_liftedTriangle v _ tri⟩)

omit [Fintype V] in
private theorem translateRegularMidpointGraph_zero (S : Set (V × Geometry.Schreier.Vertex a)) :
    translateRegularMidpointGraph v a S 0 = SimpleGraph.Hom.id := by
  refine DFunLike.ext _ _ fun e => Subtype.ext (Prod.ext ?_ ?_)
  · change translateVertex (a ^ (0 : ℤ)) e.val.1 = e.val.1
    rw [zpow_zero,translateVertex_one]
  · change translateVertex (a ^ (0 : ℤ)) e.val.2 = e.val.2
    rw [zpow_zero,translateVertex_one]

omit [Fintype V] in
private theorem translateRegularMidpointGraph_add (S : Set (V × Geometry.Schreier.Vertex a)) (k l : ℤ) :
    translateRegularMidpointGraph v a S (k + l) =
      (translateRegularMidpointGraph v a S k).comp (translateRegularMidpointGraph v a S l) := by
  refine DFunLike.ext _ _ fun e => Subtype.ext (Prod.ext ?_ ?_)
  · change translateVertex (a ^ (k + l)) e.val.1 = translateVertex (a ^ k) (translateVertex (a ^ l) e.val.1)
    rw [zpow_add,translateVertex_mul]
  · change translateVertex (a ^ (k + l)) e.val.2 = translateVertex (a ^ k) (translateVertex (a ^ l) e.val.2)
    rw [zpow_add,translateVertex_mul]

omit [Fintype V] in
def projectRegularCutEdge {S : Set (V × Geometry.Schreier.Vertex a)} (e : RegularCutEdge v a S) :
    CutEdge v a S :=
  ⟨(identityGraphToCoset v a e.val.1,identityGraphToCoset v a e.val.2),
    (identityGraphToCoset v a).map_adj e.property.1,e.property.2⟩

omit [Fintype V] in
theorem projectRegularCutEdge_translate {S : Set (V × Geometry.Schreier.Vertex a)}
    (e : RegularCutEdge v a S) (k : ℤ) :
    projectRegularCutEdge v a (translateRegularMidpointGraph v a S k e) = projectRegularCutEdge v a e :=
  Subtype.ext (Prod.ext (project_translate (v := v) (a := a) k e.val.1)
    (project_translate (v := v) (a := a) k e.val.2))

omit [Fintype V] in
theorem translateRegularMidpointGraph_apply_add {S : Set (V × Geometry.Schreier.Vertex a)}
    (k l : ℤ) (e : RegularCutEdge v a S) :
    translateRegularMidpointGraph v a S (k+l) e =
      translateRegularMidpointGraph v a S k (translateRegularMidpointGraph v a S l e) := by
  rw [translateRegularMidpointGraph_add]
  rfl

omit [Fintype V] in
/-- Two lifts of the same crossed edge differ by a power of the cyclic generator. -/
theorem exists_translate_of_projectRegularCutEdge_eq {S : Set (V × Geometry.Schreier.Vertex a)}
    {p q : RegularCutEdge v a S} (image : projectRegularCutEdge v a p = projectRegularCutEdge v a q) :
    ∃ k : ℤ, translateRegularMidpointGraph v a S k p = q := by
  have first := congrArg (fun e : CutEdge v a S => e.val.1) image
  obtain ⟨k,left_eq⟩ := same_fiber_translate first
  have right_base : q.val.2.1 = p.val.2.1 :=
    (congrArg (fun e : CutEdge v a S => e.val.2.1) image).symm
  have right_eq : q.val.2 = translateVertex (a ^ k) p.val.2 := by
    refine Prod.ext right_base ?_
    have q_edge := q.property.1.2
    have p_edge := (translateVertex_adj (a ^ k) p.property.1).2
    rw [← q_edge,← p_edge,← left_eq]
    change Geometry.Schreier.rightTranslate 1 (v.value q.val.1.1 q.val.2.1) q.val.1.2 =
      Geometry.Schreier.rightTranslate 1 (v.value q.val.1.1 p.val.2.1) q.val.1.2
    rw [right_base]
  exact ⟨k,Subtype.ext (Prod.ext left_eq.symm right_eq.symm)⟩

omit [Fintype V] in
/-- Some nonidentity deck transformation stabilizes each lifted
component. The track is compact downstairs, so two distinct crossed
edges of an infinite lifted component lie over the same edge. -/
theorem exists_nontrivial_power_stabilizing_regular_midpoint_component
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (C : (regularMidpointGraph v a S).ConnectedComponent) (infinite : C.supp.Infinite) :
    ∃ k : ℤ, a ^ k ≠ 1 ∧ C.map (translateRegularMidpointGraph v a S k) = C := by
  let _ : Infinite C.supp := infinite.to_subtype
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  obtain ⟨p,q,different,image⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun p : C.supp => projectRegularCutEdge v a p.val)
  obtain ⟨k,e_eq⟩ := exists_translate_of_projectRegularCutEdge_eq v a image
  let f := translateRegularMidpointGraph v a S k
  refine ⟨k,fun trivial => different (Subtype.ext (Subtype.ext ?_)),?_⟩
  · have moved := congrArg Subtype.val e_eq
    change (translateVertex (a^k) p.val.val.1,translateVertex (a^k) p.val.val.2) = q.val.val at moved
    simpa only [trivial,translateVertex_one] using moved
  calc
    C.map f = ((regularMidpointGraph v a S).connectedComponentMk p.val).map f := by
      rw [(C.mem_supp_iff p.val).mp p.property]
    _ = (regularMidpointGraph v a S).connectedComponentMk q.val := by
      rw [ConnectedComponent.map_mk,e_eq]
    _ = C := (C.mem_supp_iff q.val).mp q.property

omit [Fintype V] in
/-- The exponents of the deck translations preserving a component. -/
def regularMidpointStabilizer {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (regularMidpointGraph v a S).ConnectedComponent) : AddSubgroup ℤ where
  carrier := {k | C.map (translateRegularMidpointGraph v a S k) = C}
  zero_mem' := by
    change C.map (translateRegularMidpointGraph v a S 0) = C
    rw [translateRegularMidpointGraph_zero,ConnectedComponent.map_id]
  add_mem' {k l} hk hl := by
    change C.map (translateRegularMidpointGraph v a S k) = C at hk
    change C.map (translateRegularMidpointGraph v a S l) = C at hl
    change C.map (translateRegularMidpointGraph v a S (k + l)) = C
    rw [translateRegularMidpointGraph_add,← ConnectedComponent.map_comp,hl,hk]
  neg_mem' {k} hk := by
    change C.map (translateRegularMidpointGraph v a S k) = C at hk
    change C.map (translateRegularMidpointGraph v a S (-k)) = C
    have translated := congrArg (fun B => B.map (translateRegularMidpointGraph v a S (-k))) hk
    rw [ConnectedComponent.map_comp,← translateRegularMidpointGraph_add,neg_add_cancel,
      translateRegularMidpointGraph_zero,ConnectedComponent.map_id] at translated
    exact translated.symm

omit [Fintype V] in
/-- The stabilizing exponents contain all multiples of a nonzero
integer, and hence form an infinite subgroup of the integers. -/
theorem infinite_regularMidpointStabilizer
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (C : (regularMidpointGraph v a S).ConnectedComponent) (infinite : C.supp.Infinite) :
    Infinite (regularMidpointStabilizer v a C) := by
  obtain ⟨k,nonidentity,fixes⟩ := exists_nontrivial_power_stabilizing_regular_midpoint_component v a cut C infinite
  have nonzero : k ≠ 0 := fun eq => nonidentity (by rw [eq,zpow_zero])
  let A := regularMidpointStabilizer v a C
  have member : k ∈ A := fixes
  refine Infinite.of_injective (fun j : ℤ => (⟨j • k,A.zsmul_mem member j⟩ : A)) (fun i j eq => ?_)
  have same : i * k = j * k := congrArg Subtype.val eq
  exact mul_right_cancel₀ nonzero same

omit [Fintype V] in
/-- The subgroup of `G` consisting of the powers of `a` that stabilize
the lifted midpoint component. -/
def regularMidpointDeckStabilizer {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (regularMidpointGraph v a S).ConnectedComponent) : Subgroup G where
  carrier := {g | ∃ k ∈ regularMidpointStabilizer v a C, a ^ k = g}
  one_mem' := ⟨0,(regularMidpointStabilizer v a C).zero_mem,zpow_zero _⟩
  mul_mem' := by
    rintro x y ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    exact ⟨i+j,(regularMidpointStabilizer v a C).add_mem hi hj,zpow_add a i j⟩
  inv_mem' := by
    rintro x ⟨i,hi,rfl⟩
    exact ⟨-i,(regularMidpointStabilizer v a C).neg_mem hi,zpow_neg a i⟩

omit [Fintype V] in
theorem regularMidpointDeckStabilizer_isCyclic
    {S : Set (V × Geometry.Schreier.Vertex a)} (C : (regularMidpointGraph v a S).ConnectedComponent) :
    IsCyclic (regularMidpointDeckStabilizer v a C) := by
  apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers a)
  rintro x ⟨i,_,eq⟩
  exact Subgroup.mem_zpowers_iff.mpr ⟨i,eq⟩

omit [Fintype V] in
theorem infinite_regularMidpointDeckStabilizer
    {S : Set (V × Geometry.Schreier.Vertex a)} (C : (regularMidpointGraph v a S).ConnectedComponent)
    (aInfinite : Function.Injective (fun k : ℤ => a ^ k))
    (infinite : Infinite (regularMidpointStabilizer v a C)) :
    Infinite (regularMidpointDeckStabilizer v a C) := by
  let _ := infinite
  exact Infinite.of_injective (fun k : regularMidpointStabilizer v a C =>
    (⟨a ^ k.val,⟨k.val,k.property,rfl⟩⟩ : regularMidpointDeckStabilizer v a C))
    (fun _ _ eq => Subtype.ext (aInfinite (congrArg Subtype.val eq)))

end WellNestedWordProblem.AnnulusSplitting.Tracks
