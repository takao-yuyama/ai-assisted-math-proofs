import WNGeometryTreeEndCut
import WNGeometryFiniteTransporterCosets

/-! All Cayley edges crossing a fixed tree cut lie close to a
coset of the stabilizer of the cut edge, with one uniform bound. -/
namespace WNPlane.TreeAction

open Set SimpleGraph MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
noncomputable section
variable {G T V : Type} [Group G] {ev : T→G} {D : Rooted V}
variable (A : Action G V D)

@[instance_reducible] def unorderedTreeEdgeAction : MulAction G (Sym2 V) where
  smul g e := Sym2.map (A.act g) e
  one_smul e := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      change s(A.act (1:G) u,A.act (1:G) v)=s(u,v)
      exact congrArg₂ (fun x y => s(x,y)) (A.unit u) (A.unit v)
  mul_smul g h e := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      change s(A.act (g*h) u,A.act (g*h) v)=s(A.act g (A.act h u),A.act g (A.act h v))
      exact congrArg₂ (fun x y => s(x,y)) (A.mul g h u) (A.mul g h v)

/-- The action on unordered edges gives the original pointwise
stabilizer when the tree action has no inversions. -/
theorem unordered_edge_stabilizer (no : NoInversion A) {u v : V} (edge : D.Adj u v) :
    letI := unorderedTreeEdgeAction A
    MulAction.stabilizer G s(u,v) = WNPlane.FreeFactors.Fix A u ⊓ WNPlane.FreeFactors.Fix A v := by
  let _ := unorderedTreeEdgeAction A
  ext g
  rw [MulAction.mem_stabilizer_iff]
  change s(A.act g u,A.act g v)=s(u,v) ↔ (A.act g u=u ∧ A.act g v=v)
  rw [Sym2.eq_iff]
  exact ⟨fun h => h.elim id (fun swap => (no g u v edge swap.1 swap.2).elim),Or.inl⟩

def onTreeSide (o u v : V) (g : G) : Prop :=
  ((graph D).deleteEdges {s(u,v)}).Reachable u (A.act g o)

/-- A finite pool of edges in generator paths witnesses every
change of side across every tree edge. -/
theorem tree_cut_source_pool (m : Marking ev) (o : V) :
    letI := unorderedTreeEdgeAction A
    ∃ pool : Finset (Sym2 V), (↑pool : Set (Sym2 V)) ⊆ (graph D).edgeSet ∧
      ∀ (u v : V) (k : G) (t : T),
      (¬ (onTreeSide A o u v k ↔ onTreeSide A o u v (k*ev t))) →
        ∃ z∈pool, k•z=s(u,v) := by
  classical
  let _ : Finite T := Finite.of_surjective
    (fun a : {t:T // t∈m.letters} => a.val) (fun t => ⟨⟨t,m.all t⟩,rfl⟩)
  let _ := Fintype.ofFinite T
  let _ := unorderedTreeEdgeAction A
  let X := graph D
  have walk (t : T) : Nonempty (X.Walk o (A.act (ev t) o)) := (is_tree D).connected _ _
  let W (t : T) := (walk t).some
  let pool := Finset.univ.biUnion fun t => (W t).edges.toFinset
  refine ⟨pool,?_,?_⟩
  · intro z hz
    obtain ⟨t,_,path⟩ := Finset.mem_biUnion.mp hz
    exact (W t).edges_subset_edgeSet (List.mem_toFinset.mp path)
  · intro u v k t cross
    let path := (W t).map (translate A k)
    have contains : s(u,v)∈path.edges := by
      by_contra noEdge
      have connect : (X.deleteEdges {s(u,v)}).Reachable (A.act k o) (A.act (k*ev t) o) := by
        rw [WellNestedWordProblem.BassSerre.act_mul A]
        exact ⟨path.toDeleteEdge _ noEdge⟩
      exact cross ⟨fun early => early.trans connect,fun late => late.trans connect.symm⟩
    change s(u,v)∈((W t).map (translate A k)).edges at contains
    rw [Walk.edges_map,List.mem_map] at contains
    obtain ⟨z,inPath,read⟩ := contains
    exact ⟨z,Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,List.mem_toFinset.mpr inPath⟩,read⟩

/-- Changes across a cut edge along any two marked Cayley edges
can be compared by a short transporter and the cut-edge stabilizer. -/
theorem bounded_tree_cut_crossing_cosets (m : Marking ev) (o : V) (no : NoInversion A) :
    ∃ R : ℕ, ∀ (u v : V), D.Adj u v →
      ∀ (g h : G) (r s : T),
      (¬ (onTreeSide A o u v g ↔ onTreeSide A o u v (g*ev r))) →
      (¬ (onTreeSide A o u v h ↔ onTreeSide A o u v (h*ev s))) →
        ∃ k ∈ WNPlane.FreeFactors.Fix A u ⊓ WNPlane.FreeFactors.Fix A v,
          (wordDistance m).d h (k*g)≤R := by
  let _ := unorderedTreeEdgeAction A
  obtain ⟨pool,_,witness⟩ := tree_cut_source_pool A m o
  obtain ⟨R,test⟩ := bounded_transporter_difference (U := Sym2 V) m pool
  refine ⟨R,?_⟩
  intro u v edge g h r s crossG crossH
  obtain ⟨first,inA,readA⟩ := witness u v g r crossG
  obtain ⟨second,inB,readB⟩ := witness u v h s crossH
  obtain ⟨k,fix,close⟩ := test first second inA inB s(u,v) g h readA readB
  refine ⟨k,?_,close⟩
  exact (unordered_edge_stabilizer A no edge) ▸ fix

end
end WNPlane.TreeAction

#print axioms WNPlane.TreeAction.bounded_tree_cut_crossing_cosets
