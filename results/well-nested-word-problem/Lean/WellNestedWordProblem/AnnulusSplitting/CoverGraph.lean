import WNPolyhedronEdgeLifts
import WNGeometrySchreierFiniteCuts

/-! The covering with right-coset fibers, its lifted edges, and the
comparison of its lifted graph with the ordinary Schreier graph. -/

namespace WellNestedWordProblem.AnnulusSplitting

open WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.GraphEnds SimpleGraph
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {V G : Type} [DecidableEq V] [Group G]

/-- Edges of the specified complex. Pairwise adjacency in this graph does
not impose a two-dimensional face on the complex. -/
def baseGraph (K : AbstractSimplicialComplex V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ {x,y} ∈ K.faces
  symm := ⟨fun x y ⟨ne, face⟩ => ⟨ne.symm,
    show {y,x} ∈ K.faces from by simpa only [Finset.pair_comm] using face⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

/-- The vertex in the cover and the right coset indexing its sheet. -/
def liftedGraph : SimpleGraph (V × Geometry.Schreier.Vertex a) where
  Adj x y := (baseGraph K).Adj x.1 y.1 ∧ Geometry.Schreier.rightTranslate a (v.value x.1 y.1) x.2 = y.2
  symm := ⟨fun x y ⟨edge, eq⟩ => ⟨edge.symm, by
    rw [← eq, v.reverse edge.2, ← Geometry.Schreier.rightTranslate_mul,
      mul_inv_cancel, Geometry.Schreier.rightTranslate_one]⟩⟩
  loopless := ⟨fun _ edge => edge.1.ne rfl⟩

/-- The product of edge labels along a walk in the base. -/
def walkValue {x y : V} (p : (baseGraph K).Walk x y) : G :=
  (p.darts.map (fun e => v.value e.fst e.snd)).prod

private def walkEnd {x y : V} (p : (baseGraph K).Walk x y) (s : Geometry.Schreier.Vertex a) :
    Geometry.Schreier.Vertex a :=
  p.darts.foldl (fun t e => Geometry.Schreier.rightTranslate a (v.value e.fst e.snd) t) s

private theorem walkEnd_eq {x y : V} (p : (baseGraph K).Walk x y) (s : Geometry.Schreier.Vertex a) :
    walkEnd v a p s = Geometry.Schreier.rightTranslate a (walkValue v p) s := by
  induction p generalizing s with
  | nil => exact (Geometry.Schreier.rightTranslate_one a s).symm
  | @cons x z y edge rest ih =>
    change walkEnd v a rest (Geometry.Schreier.rightTranslate a (v.value x z) s) =
      Geometry.Schreier.rightTranslate a (v.value x z * walkValue v rest) s
    rw [Geometry.Schreier.rightTranslate_mul, ih]

private def liftWalk {x y : V} (p : (baseGraph K).Walk x y) (s : Geometry.Schreier.Vertex a) :
    (liftedGraph v a).Walk (x,s) (y,walkEnd v a p s) := by
  induction p generalizing s with
  | nil => exact .nil
  | @cons x z y edge rest ih =>
    exact (ih (Geometry.Schreier.rightTranslate a (v.value x z) s)).cons ⟨edge,rfl⟩

private lemma liftWalk_length {x y : V} (p : (baseGraph K).Walk x y) (s : Geometry.Schreier.Vertex a) :
    (liftWalk v a p s).length = p.length := by
  induction p generalizing s with
  | nil => rfl
  | @cons x z y edge rest ih =>
    change (liftWalk v a rest (Geometry.Schreier.rightTranslate a (v.value x z) s)).length + 1 =
      rest.length + 1
    rw [ih]

/-- Triangles of the base complex with consistently lifted vertices. -/
def liftedTriangles : Set (Set (V × Geometry.Schreier.Vertex a)) :=
  {cell | ∃ x y z : V × Geometry.Schreier.Vertex a, {x.1,y.1,z.1} ∈ K.faces ∧
    (liftedGraph v a).Adj x y ∧ (liftedGraph v a).Adj y z ∧ (liftedGraph v a).Adj z x ∧
    cell = {x,y,z}}

/-- The cocycle law closes the lift of the boundary of an actual triangular face. -/
theorem lifted_triangle_of_face {x y z : V} (face : {x,y,z} ∈ K.faces)
    (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) (s : Geometry.Schreier.Vertex a) :
    ({(x,s), (y,Geometry.Schreier.rightTranslate a (v.value x y) s),
      (z,Geometry.Schreier.rightTranslate a (v.value x z) s)} : Set (V × Geometry.Schreier.Vertex a)) ∈
      liftedTriangles v a := by
  have subface {c d : V} (hc : c ∈ ({x,y,z} : Finset V)) (hd : d ∈ ({x,y,z} : Finset V)) :
      {c,d} ∈ K.faces := by
    refine (K.isRelLowerSet_faces face).2 ?_ (by simp)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hc
    · exact hd
  let t := Geometry.Schreier.rightTranslate a (v.value x y) s
  let u := Geometry.Schreier.rightTranslate a (v.value x z) s
  have e₁ : (liftedGraph v a).Adj (x,s) (y,t) := ⟨⟨xy,subface (by simp) (by simp)⟩,rfl⟩
  have e₂ : (liftedGraph v a).Adj (x,s) (z,u) := ⟨⟨zx.symm,subface (by simp) (by simp)⟩,rfl⟩
  refine ⟨(x,s),(y,t),(z,u),face,e₁,⟨⟨yz,subface (by simp) (by simp)⟩,?_⟩,e₂.symm,rfl⟩
  change Geometry.Schreier.rightTranslate a (v.value y z) (Geometry.Schreier.rightTranslate a (v.value x y) s) =
    Geometry.Schreier.rightTranslate a (v.value x z) s
  rw [← Geometry.Schreier.rightTranslate_mul, v.triangle x y z face]

variable [Fintype V]

@[instance_reducible]
def graphLocallyFinite : (liftedGraph v a).LocallyFinite := by
  intro x
  apply Set.Finite.fintype
  apply (Set.finite_range (fun y : V => (y, Geometry.Schreier.rightTranslate a (v.value x.1 y) x.2))).subset
  intro y edge
  exact ⟨y.1, Prod.ext rfl edge.2⟩

section AssociatedCover

@[instance_reducible]
def cosetAction (a : G) : MulAction Gᵐᵒᵖ (Geometry.Schreier.Vertex a) where
  smul g s := Geometry.Schreier.rightTranslate a g.unop s
  one_smul s := Geometry.Schreier.rightTranslate_one a s
  mul_smul g h s := Geometry.Schreier.rightTranslate_mul a h.unop g.unop s

@[instance_reducible]
def cosetTopology (a : G) : TopologicalSpace (Geometry.Schreier.Vertex a) := ⊥

attribute [local instance] cosetAction cosetTopology

local instance instDiscreteTopologyVertex_wNAnnulusCoverGraph (a : G) : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

abbrev CosetCover := v.TotalSpace (A := Geometry.Schreier.Vertex a)

abbrev projection : CosetCover v a → Carrier K := v.proj

theorem isCoveringMap : IsCoveringMap (projection v a) := v.isCoveringMap

abbrev fiberAtVertex (x : V) (s : Geometry.Schreier.Vertex a) :
    projection v a ⁻¹' {vertex K x} :=
  v.vertexFiber x s

/-- The combinatorial vertices are exactly the points above the geometric vertices. -/
def vertexEquiv : (V × Geometry.Schreier.Vertex a) ≃ (projection v a ⁻¹' Set.range (vertex K)) := by
  refine Equiv.ofBijective (fun p => ⟨(fiberAtVertex v a p.1 p.2).val,⟨p.1,rfl⟩⟩) ⟨?_,?_⟩
  · intro p q eq
    have same := congrArg Subtype.val eq
    exact Prod.ext (vertex_injective K (congrArg (projection v a) same))
      (congrArg (fun e : CosetCover v a => e.snd) same)
  · rintro ⟨⟨x,s⟩,hx⟩
    obtain ⟨i,hi⟩ := hx
    change vertex K i = x at hi
    subst x
    exact ⟨(i,s),rfl⟩

theorem liftedGraph_adj_iff_monodromy {x y : V} (edge : (baseGraph K).Adj x y)
    (s t : Geometry.Schreier.Vertex a) :
    (liftedGraph v a).Adj (x,s) (y,t) ↔
      (isCoveringMap v a).monodromy (.mk (edgePath edge.2)) (fiberAtVertex v a x s) =
        fiberAtVertex v a y t := by
  rw [show (isCoveringMap v a).monodromy (.mk (edgePath edge.2)) (fiberAtVertex v a x s)
      = fiberAtVertex v a y (Geometry.Schreier.rightTranslate a (v.value x y) s) from
    v.monodromy_edgePath edge.2 s]
  constructor
  · intro lifted
    rw [lifted.2]
  · intro eq
    exact ⟨edge, congrArg (fun e : projection v a ⁻¹' {vertex K y} => e.val.snd) eq⟩

/-- Lift an actual geometric face, specifying the sheet at a chosen vertex.
The lifted vertices are indexed by the edge labels of that face. -/
theorem exists_geometric_face_lift {cell : Finset V} (face : cell ∈ K.faces)
    {root : V} (hr : root ∈ cell) (s : Geometry.Schreier.Vertex a) :
    ∃ f : C(simplex cell, CosetCover v a),
      (∀ x, projection v a (f x) = faceInclusion face x) ∧
      ∀ (x : V) (hx : x ∈ cell), f (faceVertex (K := K) hx) =
        (fiberAtVertex v a x (Geometry.Schreier.rightTranslate a (v.value root x) s)).val := by
  exact ⟨v.liftFace face hr s, v.liftFace_proj face hr s,
    fun _ hx => v.liftFace_vertex face hr hx s⟩

end AssociatedCover

variable {T : Type} {ev : T → G} (m : Marking ev) {b : V}

private lemma near_base_fiber (connected : (baseGraph K).Preconnected) :
    ∃ N : ℕ, ∀ x : V × Geometry.Schreier.Vertex a,
      ∃ s, x ∈ walkBall (liftedGraph v a) (b,s) N := by
  classical
  let p (x : V) : (baseGraph K).Walk b x := Classical.choice (connected b x)
  let N := Finset.univ.sup (fun x => (p x).length)
  refine ⟨N, ?_⟩
  rintro ⟨x,t⟩
  obtain ⟨s, endEq⟩ := (Geometry.Schreier.rightTranslate a (walkValue v (p x))).surjective t
  rw [← walkEnd_eq v a (p x) s] at endEq
  refine ⟨s, ?_⟩
  rw [← endEq]
  exact ⟨liftWalk v a (p x) s, (liftWalk_length v a (p x) s).le.trans
    (Finset.le_sup (f := fun q : V => (p q).length) (Finset.mem_univ x))⟩

omit [Fintype V] in
private lemma bounded_base_steps
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t) :
    ∃ N : ℕ, ∀ {s t}, (Geometry.Schreier.graph m a).Adj s t →
      (b,t) ∈ walkBall (liftedGraph v a) (b,s) N := by
  classical
  choose p label using loops
  let N := m.letters.toFinset.sup (fun t => (p t).length)
  refine ⟨N, ?_⟩
  intro s t adjacent
  obtain ⟨g, eq⟩ := Geometry.Schreier.adj_translate m a adjacent
  rw [← label g, ← walkEnd_eq v a (p g) s] at eq
  rw [← eq]
  exact ⟨liftWalk v a (p g) s, (liftWalk_length v a (p g) s).le.trans
    (Finset.le_sup (f := fun t : T => (p t).length) (List.mem_toFinset.mpr (m.all g)))⟩

private lemma bounded_projection_steps :
    ∃ N : ℕ, ∀ {x y}, (liftedGraph v a).Adj x y →
      y.2 ∈ walkBall (Geometry.Schreier.graph m a) x.2 N := by
  classical
  choose word label using fun q : V × V => m.generates (v.value q.1 q.2)
  let N := Finset.univ.sup (fun q => (word q).length)
  refine ⟨N, ?_⟩
  intro x y edge
  have eq := edge.2
  rw [← label (x.1,y.1)] at eq
  rw [← eq]
  obtain ⟨p, le⟩ := Geometry.Schreier.walk_of_word m a (word (x.1,y.1)) x.2
  exact ⟨p, le.trans (Finset.le_sup (f := fun q : V × V => (word q).length)
    (Finset.mem_univ (x.1,y.1)))⟩

include m in
theorem liftedGraph_preconnected (connected : (baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t) :
    (liftedGraph v a).Preconnected := by
  obtain ⟨_, near⟩ := near_base_fiber v a (b := b) connected
  obtain ⟨_, edgeLift⟩ := bounded_base_steps v a m loops
  have reachable {s t : Geometry.Schreier.Vertex a} (p : (Geometry.Schreier.graph m a).Walk s t) :
      (liftedGraph v a).Reachable (b,s) (b,t) := by
    induction p with
    | nil => exact ⟨.nil⟩
    | cons adj _ ih =>
      obtain ⟨q,_⟩ := edgeLift adj
      exact (show (liftedGraph v a).Reachable _ _ from ⟨q⟩).trans ih
  intro x y
  obtain ⟨s,p,_⟩ := near x
  obtain ⟨t,q,_⟩ := near y
  obtain ⟨r⟩ := Geometry.Schreier.graph_preconnected m a s t
  have start : (liftedGraph v a).Reachable x (b,s) := ⟨p.reverse⟩
  exact start.trans ((reachable r).trans ⟨q⟩)

include m in
/-- Restricting a finite cut to the fiber over the base vertex gives
a finite cut of the ordinary Schreier graph. -/
theorem finiteCut_on_base_fiber (connected : (baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S) :
    FiniteCut (Geometry.Schreier.graph m a) ((fun s => (b,s)) ⁻¹' S) := by
  let _ := graphLocallyFinite v a
  obtain ⟨M,near⟩ := near_base_fiber v a (b := b) connected
  obtain ⟨R,step⟩ := bounded_base_steps v a m loops
  let includeFiber (s : Geometry.Schreier.Vertex a) : V × Geometry.Schreier.Vertex a := (b,s)
  have injective : Function.Injective includeFiber := fun _ _ h => congrArg Prod.snd h
  exact cut.preimage_of_bounded_walks includeFiber R M (fun _ finite => finite.preimage injective.injOn)
    near (fun adjacent => step adjacent)

include m in
/-- A finite cut of the ordinary Schreier graph pulls back to the
whole presentation graph over the same cosets. -/
theorem finiteCut_on_coset_coordinate (b : V) {S : Set (Geometry.Schreier.Vertex a)}
    (cut : FiniteCut (Geometry.Schreier.graph m a) S) : FiniteCut (liftedGraph v a) (Prod.snd ⁻¹' S) := by
  let _ := Geometry.Schreier.graphLocallyFinite m a
  obtain ⟨R,step⟩ := bounded_projection_steps v a m
  have proper (B : Set (Geometry.Schreier.Vertex a)) (small : B.Finite) :
      (Prod.snd ⁻¹' B : Set (V × Geometry.Schreier.Vertex a)).Finite :=
    (Set.finite_univ.prod small).subset (fun _ h => ⟨Set.mem_univ _,h⟩)
  exact cut.preimage_of_bounded_walks Prod.snd R 0 proper
    (fun t => ⟨(b,t),.nil,le_rfl⟩) (fun adjacent => step adjacent)

/-- The projection onto the coset coordinate and the inclusion of the
base fiber transfer finite cuts in both directions. -/
theorem exists_finiteCut_iff (connected : (baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t) :
    (∃ S, FiniteCut (liftedGraph v a) S) ↔ ∃ S, FiniteCut (Geometry.Schreier.graph m a) S := by
  let _ := graphLocallyFinite v a
  let _ := Geometry.Schreier.graphLocallyFinite m a
  constructor
  · rintro ⟨S, cut⟩
    exact ⟨_,finiteCut_on_base_fiber v a m connected loops cut⟩
  · rintro ⟨S, cut⟩
    exact ⟨_,finiteCut_on_coset_coordinate v a m b cut⟩

theorem nontrivial_end_iff (connected : (baseGraph K).Preconnected)
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t) :
    Nontrivial (liftedGraph v a).end ↔ Nontrivial (Geometry.Schreier.graph m a).end := by
  let _ := graphLocallyFinite v a
  let _ := Geometry.Schreier.graphLocallyFinite m a
  exact (nontrivial_end_iff_finite_cut (liftedGraph_preconnected v a m connected loops)).trans
    ((exists_finiteCut_iff v a m connected loops).trans
      (nontrivial_end_iff_finite_cut (Geometry.Schreier.graph_preconnected m a)).symm)

end

end WellNestedWordProblem.AnnulusSplitting
