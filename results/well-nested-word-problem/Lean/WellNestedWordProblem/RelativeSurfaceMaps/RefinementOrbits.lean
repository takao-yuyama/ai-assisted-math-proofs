import WellNestedWordProblem.RelativeSurfaceMaps.RefinedEdgeGroups

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
attribute [local instance] WNPlane.projectInstance

private def DartCover {G U : Type} [Group G] {r : Rooted U} (A : Action G U r) : Prop :=
  ∃ es : List (Edge r), ∀ e, ∃ f ∈ es, ∃ g : G, (A).onEdge g f = e

private theorem dartCover_iff {G U : Type} [Group G] {r : Rooted U} (A : Action G U r) :
    DartCover A ↔ FiniteEdgeOrbits A := by
  classical
  let undirected (e : Edge r) : Upper r := (endpoints r e.edge).choose
  have ends (e : Edge r) : Ends r (undirected e) e.src e.dst :=
    (endpoints r e.edge).choose_spec
  constructor
  · rintro ⟨rs,full⟩
    refine ⟨rs.map undirected,fun u => ?_⟩
    obtain ⟨e, mem, g, eq⟩ := full (downward u)
    refine ⟨undirected e,List.mem_map.mpr ⟨e,mem,rfl⟩,g,?_⟩
    have moved := move_ends A g (ends e)
    change Ends r _ ((A).onEdge g e).src ((A).onEdge g e).dst at moved
    rw [eq] at moved
    exact ends_unique r moved (Or.inl ⟨rfl,rfl⟩)
  · rintro ⟨us,full⟩
    refine ⟨us.flatMap (fun u => [downward u,(downward u).rev]),fun e => ?_⟩
    obtain ⟨f,mem,g,found⟩ := full (undirected e)
    have moved := moveEdge_spec A g f
    rw [found] at moved
    have forward (h : (A).onEdge g (downward f) = e) :
        ∃ k ∈ us.flatMap (fun u => [downward u,(downward u).rev]), ∃ k' : G, (A).onEdge k' k = e :=
      ⟨downward f,List.mem_flatMap.mpr ⟨f,mem,by simp⟩,g,h⟩
    have reverse (h : (A).onEdge g (downward f).rev = e) :
        ∃ k ∈ us.flatMap (fun u => [downward u,(downward u).rev]), ∃ k' : G, (A).onEdge k' k = e :=
      ⟨(downward f).rev,List.mem_flatMap.mpr ⟨f,mem,by simp⟩,g,h⟩
    rcases moved with ⟨l,k⟩|⟨l,k⟩ <;> rcases ends e with ⟨x,y⟩|⟨x,y⟩
    · exact forward (Edge.ext (l.symm.trans x) (k.symm.trans y))
    · exact reverse (Edge.ext (k.symm.trans y) (l.symm.trans x))
    · exact reverse (Edge.ext (l.symm.trans x) (k.symm.trans y))
    · exact forward (Edge.ext (k.symm.trans y) (l.symm.trans x))

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q))
variable (P : Attachment d W s b)
local notation "R" => refinedTree d W s b P
local notation "A" => refinedAction d W s b P

include d in
private theorem finOrbits (old : FiniteOrbits a) : Finite (Orbit a) := by
  obtain ⟨vs,all⟩ := old
  apply WNPlane.finite_of_list (vs.map (orbitOf a))
  intro q
  obtain ⟨v,mem,g,eq⟩ := all (d.point q)
  exact List.mem_map.mpr ⟨v,mem,(orbit_act a g v).symm.trans
    ((congrArg (orbitOf a) eq).trans (d.class_point q))⟩

private noncomputable def representativePoint (q : Orbit a) (z : W q) : Bundle W :=
  toBundle W ⟨d.point q,q,z,d.class_point q⟩

private theorem representative_adj (q : Orbit a) {u v : W q} (e : (s q).Adj u v) :
    (R).Adj (representativePoint d W q u) (representativePoint d W q v) := by
  let w := d.point q
  have eq : orbitOf a w = q := d.class_point q
  change (R).Adj (toBundle W ⟨w,q,u,eq⟩) (toBundle W ⟨w,q,v,eq⟩)
  generalize w = z at eq ⊢
  cases eq
  exact inside_adj d W s b P z u v e

private theorem representative_move (q : Orbit a) (g : Fix a (d.point q)) (z : W q) :
    (A).act (g : G) (representativePoint d W q z) = representativePoint d W q ((b q).act g z) := by
  let p : Point W := ⟨d.point q,q,z,d.class_point q⟩
  change toBundle W (move d W s b g p) = toBundle W ⟨d.point q,q,_,d.class_point q⟩
  apply congrArg (toBundle W)
  apply point_ext W (x := move d W s b g p) (y := ⟨d.point q,q,_,d.class_point q⟩)
    g.property rfl
  have eq : localElement d W g p = g := by
    apply Subtype.ext
    change (coord d (a.act g (d.point q)))⁻¹ * g.val * coord d (d.point q) = g.val
    rw [show a.act g (d.point q) = d.point q from g.property]
    simp
  exact heq_of_eq (congrArg (fun h => (b q).act h z) eq)

private theorem transport_from_home (v : V) (z : W (orbitOf a v)) :
    (A).act (coord d v) (representativePoint d W (orbitOf a v) z) = place W v z := by
  let p : Point W := ⟨home d v,orbitOf a v,z,d.class_point (orbitOf a v)⟩
  change toBundle W (move d W s b (coord d v) p) = toBundle W ⟨v,orbitOf a v,z,rfl⟩
  apply congrArg (toBundle W)
  apply point_ext W (x := move d W s b (coord d v) p) (y := ⟨v,orbitOf a v,z,rfl⟩)
    (locates d v) rfl
  have eq : localElement d W (coord d v) p = 1 := by
    apply Subtype.ext
    change (coord d (a.act (coord d v) (home d v)))⁻¹ * coord d v * coord d (home d v) = 1
    rw [locates]
    simp
  exact heq_of_eq (by change (b (orbitOf a v)).act (localElement d W (coord d v) p) z = z
                      rw [eq]
                      exact (b (orbitOf a v)).unit z)

/-- The actual glued action has finitely many vertex orbits whenever
the base action and the representative local actions do. -/
theorem finite_refined_vertices (old : FiniteOrbits a) (local_ : ∀ q, FiniteOrbits (b q)) :
    FiniteOrbits A := by
  classical
  let _ := finOrbits d old
  let _ := Fintype.ofFinite (Orbit a)
  choose vs covers using local_
  let os : List (Orbit a) := Finset.univ.toList
  refine ⟨os.flatMap (fun q => (vs q).map (representativePoint d W q)),fun x => ?_⟩
  obtain ⟨z,hz⟩ := place_surjective W x.1 x rfl
  let q := orbitOf a x.1
  obtain ⟨u,mem,g,eq⟩ := covers q z
  refine ⟨representativePoint d W q u, List.mem_flatMap.mpr
    ⟨q,by simp [os],List.mem_map.mpr ⟨u,mem,rfl⟩⟩,coord d x.1 * g.val,?_⟩
  rw [act_mul,representative_move,eq]
  exact (transport_from_home d W s b P x.1 z).trans hz

private noncomputable def representativeDart (q : Orbit a) (e : Edge (s q)) : Edge R :=
  ⟨representativePoint d W q e.src,representativePoint d W q e.dst,
    representative_adj d W s b P q e.edge⟩

private noncomputable def bridgeDart (e : Edge t) : Edge R :=
  ⟨attached (Fiber W) P.pin e,attached (Fiber W) P.pin e.rev,bridge_adj d W s b P e⟩

private theorem bridge_move (g : G) (e : Edge t) :
    (A).onEdge g (bridgeDart d W s b P e) = bridgeDart d W s b P (a.onEdge g e) := by
  apply Edge.ext
  · exact P.equivariant g e
  · exact P.equivariant g e.rev

/-- Every glued edge is a translate of an edge in a representative
local tree or of an original edge's bridge. Both lists are finite. -/
theorem finite_refined_edges (oldV : FiniteOrbits a) (oldE : FiniteEdgeOrbits a)
    (local_ : ∀ q, FiniteEdgeOrbits (b q)) : FiniteEdgeOrbits A := by
  classical
  apply (dartCover_iff A).mp
  let _ := finOrbits d oldV
  let _ := Fintype.ofFinite (Orbit a)
  have items (q : Orbit a) := (dartCover_iff (b q)).mpr (local_ q)
  choose es covers using items
  obtain ⟨fs,oldCovers⟩ := (dartCover_iff a).mpr oldE
  let os : List (Orbit a) := Finset.univ.toList
  refine ⟨os.flatMap (fun q => (es q).map (representativeDart d W s b P q)) ++
    fs.map (bridgeDart d W s b P),?_⟩
  intro e
  rcases edge_from_set d W s b P e.edge with ⟨v,x,y,h,hx,hy⟩|⟨f,hx,hy⟩
  · let q := orbitOf a v
    let e' : Edge (s q) := ⟨x,y,h⟩
    obtain ⟨r,mem,g,eq⟩ := covers q e'
    refine ⟨representativeDart d W s b P q r,
      List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨q,by simp [os],List.mem_map.mpr ⟨r,mem,rfl⟩⟩),coord d v * g.val,?_⟩
    have point (u w : W q) (same : (b q).act g u = w) :
        (A).act (coord d v * g.val) (representativePoint d W q u) = place W v w := by
      rw [act_mul,representative_move,same]
      exact transport_from_home d W s b P v w
    exact Edge.ext ((point _ _ (congrArg Edge.src eq)).trans hx.symm)
      ((point _ _ (congrArg Edge.dst eq)).trans hy.symm)
  · obtain ⟨r,mem,g,eq⟩ := oldCovers f
    refine ⟨bridgeDart d W s b P r,List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩),g,?_⟩
    rw [bridge_move,eq]
    exact Edge.ext hx.symm hy.symm

#print axioms finite_refined_vertices
#print axioms finite_refined_edges
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
