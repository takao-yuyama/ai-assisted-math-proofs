/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache-2.0. See licenses/LICENSE-TauCeti.
Adapted from TauCeti/GroupTheory/GTree/Lifting.lean at
2843bb3f0450e701334fe1dddc734c847d207883. Local declaration names have been changed.
-/
import WellNestedWordProblem.RelativeSurfaceMaps.BassUniversal
import WNBassVertexGerms

/-! The coset-graph argument of Tau Ceti's
`GTree.Lifting.eq_stabilizer_vertex_of_closure_eq_top`, adapted to the
connected fundamental domain and undirected edge orbits of a rooted action. -/

namespace WellNestedWordProblem.BassSerre

open MullerSchupp.GroupTree SimpleGraph WNPlane.FreeFactors WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (d : Domain a) (K : Orbit a → Subgroup G)

private abbrev CosetVertex := Σ q : Orbit a, G ⧸ K q

private def coset (q : Orbit a) (g : G) : CosetVertex K :=
  ⟨q, (g : G ⧸ K q)⟩

private theorem coset_eq {q : Orbit a} {g h : G} :
    coset K q g = coset K q h ↔ g⁻¹ * h ∈ K q :=
  ⟨fun eq => QuotientGroup.eq.mp (sigma_mk_injective (β := fun q : Orbit a => G ⧸ K q) eq),
    fun mem => congrArg (Sigma.mk q) (QuotientGroup.eq.mpr mem)⟩

private def liftVertex (g : G) (v : V) : CosetVertex K :=
  coset K (orbitOf a v) (g * coord d v)

variable (inside : ∀ q, K q ≤ Fix a (d.point q))

private def project (v : CosetVertex K) : V :=
  Quotient.liftOn v.2 (fun g => a.act g (d.point v.1)) (by
    intro g h related
    have fixed : a.act (g⁻¹ * h) (d.point v.1) = d.point v.1 :=
      inside v.1 ((QuotientGroup.leftRel_apply).mp related)
    calc
      _ = a.act g (a.act (g⁻¹ * h) (d.point v.1)) := congrArg (a.act g) fixed.symm
      _ = _ := by rw [← act_mul, mul_inv_cancel_left])

private theorem project_lift (g : G) (v : V) :
    project d K inside (liftVertex d K g v) = a.act g v := by
  change a.act (g * coord d v) (home d v) = a.act g v
  rw [act_mul, locates]

private def oriented (q : EdgeClass a) (forward : Bool) : Edge t :=
  if forward then representative d q else (representative d q).rev

private theorem on_oriented (q : EdgeClass a) (g : G) (b : Bool) :
    a.onEdge g (oriented d q b) = points (a := a) g b (representative d q) := by
  cases b <;> rfl

private def CosetAdj (u v : CosetVertex K) : Prop :=
  ∃ (q : EdgeClass a) (g : G) (b : Bool),
    let e := oriented d q b
    u = liftVertex d K g e.src ∧ v = liftVertex d K g e.dst

private theorem adj_projects {u v : CosetVertex K} (h : CosetAdj d K u v) :
    (graph t).Adj (project d K inside u) (project d K inside v) := by
  obtain ⟨q,g,b,rfl,rfl⟩ := h
  rw [project_lift, project_lift]
  exact a.edge g (oriented d q b).edge

private def cosetGraph : SimpleGraph (CosetVertex K) where
  Adj := CosetAdj d K
  symm := ⟨fun u v ⟨q,g,b,left,right⟩ => by
    cases b
    · exact ⟨q,g,true,right,left⟩
    · exact ⟨q,g,false,right,left⟩⟩
  loopless := ⟨fun _ h => (adj_projects d K inside h).ne rfl⟩

private def projectHom : cosetGraph d K inside →g graph t :=
  ⟨project d K inside, adj_projects d K inside⟩

variable (no : NoInversion a)
variable (left : ∀ (q : EdgeClass a) (r : Rim (a := a) (representative d q)),
  (leftRim d (representative d q) r : G) ∈ K (orbitOf a (representative d q).src))
variable (right : ∀ (q : EdgeClass a) (r : Rim (a := a) (representative d q)),
  (rightRim d (representative d q) r : G) ∈ K (orbitOf a (representative d q).dst))

include no left right in
private theorem eq_of_projected_adj {u v u' v' : CosetVertex K}
    (h : CosetAdj d K u v) (h' : CosetAdj d K u' v')
    (sameSrc : project d K inside u = project d K inside u')
    (sameDst : project d K inside v = project d K inside v') : u = u' ∧ v = v' := by
  obtain ⟨q,g,b,rfl,rfl⟩ := h
  obtain ⟨q',g',b',rfl,rfl⟩ := h'
  simp only [project_lift] at sameSrc sameDst
  have eq : a.onEdge g (oriented d q b) = a.onEdge g' (oriented d q' b') :=
    Edge.ext sameSrc sameDst
  rw [on_oriented, on_oriented] at eq
  have sameOrbit : q = q' := (class_of_points (d := d) q g b).symm.trans
    ((congrArg (orbitEdge a) eq).trans (class_of_points (d := d) q' g' b'))
  subst q'
  have sameDirection := CyclicVertex.different_bits no _ _ _ _ _ eq
  subst b'
  let e := representative d q
  have move : a.onEdge g e = a.onEdge g' e := by
    cases b
    · exact congrArg Edge.rev eq
    · exact eq
  have fixes : a.onEdge (g⁻¹ * g') e = e := by
    have action_mul (x y : G) : a.onEdge (x * y) e = a.onEdge x (a.onEdge y e) := edge_mul a x y e
    rw [action_mul, ← move, ← action_mul, inv_mul_cancel]
    exact edge_one a e
  let r : Rim (a := a) e := ⟨g⁻¹ * g', congrArg Edge.src fixes, congrArg Edge.dst fixes⟩
  have endpoint (x : V) (mem : (coord d x)⁻¹ * (g⁻¹ * g') * coord d x ∈ K (orbitOf a x)) :
      liftVertex d K g x = liftVertex d K g' x := by
    apply (coset_eq K).mpr
    have conjugate : (g * coord d x)⁻¹ * (g' * coord d x) =
        (coord d x)⁻¹ * (g⁻¹ * g') * coord d x := by group
    exact conjugate ▸ mem
  have src := endpoint e.src (left q r)
  have dst := endpoint e.dst (right q r)
  cases b
  · exact ⟨dst,src⟩
  · exact ⟨src,dst⟩

include no left right in
private theorem eq_of_connected_cosets {u v : CosetVertex K}
    (h : (cosetGraph d K inside).Reachable u v)
    (same : project d K inside u = project d K inside v) : u = v := by
  classical
  let f := projectHom d K inside
  let p := h.some.toPath
  have trail : (p.val.map f).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_map]
    apply p.property.isTrail.edges_nodup.map_on
    intro x hx y hy image
    induction x using Sym2.inductionOn with
    | hf s t =>
      induction y using Sym2.inductionOn with
      | hf s' t' =>
        have first := p.val.adj_of_mem_edges hx
        have second := p.val.adj_of_mem_edges hy
        rcases Sym2.eq_iff.mp image with ⟨hs,ht⟩ | ⟨hs,ht⟩
        · obtain ⟨rfl,rfl⟩ := eq_of_projected_adj d K inside no left right first second hs ht
          rfl
        · obtain ⟨rfl,rfl⟩ := eq_of_projected_adj d K inside no left right first second.symm hs ht
          exact Sym2.eq_swap
  have path := ((is_tree t).isAcyclic.isPath_iff_isTrail _).mpr trail
  have empty := path.nil_iff_eq.mpr same
  have empty' : p.val.Nil := (Walk.nil_map_iff _).mp empty
  exact empty'.eq

private theorem reach_domain (g : G) (q : Orbit a) :
    (cosetGraph d K inside).Reachable (coset K (orbitOf a t.root) g) (coset K q g) := by
  induction q using (measure d.level).wf.induction with
  | h q ih =>
    by_cases root : q = orbitOf a t.root
    · exact root ▸ .rfl
    obtain ⟨p,lower,adj⟩ := d.link q root
    let e : Edge t := ⟨d.point p,d.point q,adj⟩
    have rep : ∃ b, oriented d (orbitEdge a e) b = e := by
      rcases WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.physical_rep d e (home_point d p) (home_point d q) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, congrArg Edge.rev h⟩
    obtain ⟨b,hb⟩ := rep
    have lifted : (cosetGraph d K inside).Adj (coset K p g) (coset K q g) := by
      refine ⟨orbitEdge a e,g,b,?_⟩
      rw [hb]
      simp [e, liftVertex, d.class_point]
    exact (ih p lower).trans lifted.reachable

private theorem reach_transport (g : G) (q : EdgeClass a) :
    (cosetGraph d K inside).Reachable (coset K (orbitOf a t.root) g)
      (coset K (orbitOf a t.root) (g * generator d q)) := by
  let e := representative d q
  have edge : (cosetGraph d K inside).Adj (coset K (orbitOf a e.src) g)
      (coset K (orbitOf a e.dst) (g * generator d q)) := by
    refine ⟨q,g * (coord d e.src)⁻¹,true,?_⟩
    change coset K _ g = liftVertex d K _ e.src ∧ coset K _ _ = liftVertex d K _ e.dst
    exact ⟨congrArg (coset K _) (inv_mul_cancel_right _ _).symm,
      congrArg (coset K _) (mul_assoc _ _ _).symm⟩
  exact (reach_domain d K inside g _).trans
    (edge.reachable.trans (reach_domain d K inside (g * generator d q) _).symm)

include inside no left right in
/-- Vertex subgroups containing the incident edge groups are full stabilizers
if, together with the edge transports, they generate the acting group. -/
theorem eq_fix_of_closure_eq_top
    (generate : Subgroup.closure ((⋃ q, (K q : Set G)) ∪ Set.range (generator d)) = ⊤)
    (q : Orbit a) : K q = Fix a (d.point q) := by
  refine le_antisymm (inside q) fun g fixed => ?_
  let root := orbitOf a t.root
  have moveRoot (k h : G) : (cosetGraph d K inside).Reachable
      (coset K root h) (coset K root (h * k)) := by
    have hk : k ∈ Subgroup.closure ((⋃ q, (K q : Set G)) ∪ Set.range (generator d)) :=
      generate ▸ Subgroup.mem_top k
    induction hk using Subgroup.closure_induction generalizing h with
    | mem k hk =>
      rcases hk with hk | ⟨e,rfl⟩
      · obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hk
        have same : coset K p h = coset K p (h * k) :=
          (coset_eq K).mpr (by rwa [inv_mul_cancel_left])
        exact (reach_domain d K inside h p).trans
          (same ▸ (reach_domain d K inside (h * k) p).symm)
      · exact reach_transport d K inside h e
    | one => rw [mul_one]
    | mul x y _ _ hx hy => rw [← mul_assoc]; exact (hx h).trans (hy (h * x))
    | inv x _ hx => simpa only [inv_mul_cancel_right] using (hx (h * x⁻¹)).symm
  have middle : (cosetGraph d K inside).Reachable (coset K root 1) (coset K root g) := by
    simpa only [one_mul] using moveRoot g 1
  have path := (reach_domain d K inside 1 q).symm.trans
    (middle.trans (reach_domain d K inside g q))
  have eq := eq_of_connected_cosets d K inside no left right path ((act_one a _).trans fixed.symm)
  simpa only [inv_one, one_mul] using (coset_eq K).mp eq

end

end WellNestedWordProblem.BassSerre

#print axioms WellNestedWordProblem.BassSerre.eq_fix_of_closure_eq_top
