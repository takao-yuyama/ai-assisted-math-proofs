import WellNestedWordProblem.MalnormalSpecialQuotients.UseFilledHierarchy
import WellNestedWordProblem.MalnormalSpecialQuotients.EdgeLayerComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WNGeometryTreeVertexQC
import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity

/-! The tree combination theorem reduces to the case of one
geometric edge orbit. Collapsing all other edges lowers the number
of ordered edge orbits in each of the resulting vertex groups. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open WNPlane.FreeFactors WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance
noncomputable section

def AlmostMalnormalSingleEdgeCombination : Prop :=
  ∀ {A G V T : Type} [Group A] [Group G] {gen : T → A},
    letI := WNPlane.projectLaw A
    ∀ (m : Marking gen) (C : ℕ), Rips.FourPoint (wordDistance m) C →
    ∀ (f : G →* A), Function.Injective f →
      (∃ R, SetConvex (wordDistance m) (f.range : Set A) R) →
    ∀ (X : SimpleGraph V) [MulAction G V],
      X.IsTree → ∀ _moves : WNPlane.TreeAction.Preserves G X,
      WithoutInversions G X → Cocompact (A := G) X →
      (∃ u v, X.Adj u v ∧ ∀ x y, X.Adj x y → Cross G u v x y) →
      (∀ u v, X.Adj u v →
        let H : Subgroup G := MulAction.stabilizer G u ⊓ MulAction.stabilizer G v
        (∃ R, SetConvex (wordDistance m) (H.map f : Set A) R) ∧
        ∀ g : G, Infinite (H ⊓ H.map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ H) →
      (∀ v : V, VirtualFiniteSpecialModel (MulAction.stabilizer G v)) →
      VirtualFiniteSpecialModel G

private def toMarkedHom {A G : Type} [a : Group A] [Group G] (f : G →* A) :
    letI := @WNPlane.projectLaw A a
    letI : Group A := @Electric.Combing.toGroup A this
    G →* A := ⟨⟨f,f.map_one⟩,f.map_mul⟩

private theorem almost_malnormal_of_subgroup_inclusion {G : Type} [Group G] (K : Subgroup G)
    (H : Subgroup K) (am : ∀ g : G, Infinite ((H.map K.subtype) ⊓
      (H.map K.subtype).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ H.map K.subtype)
    (g : K) (inf : Infinite (H ⊓ H.map (MulAut.conj g).toMonoidHom : Subgroup K)) :
    g ∈ H := by
  let A := H ⊓ H.map (MulAut.conj g).toMonoidHom
  let B := H.map K.subtype ⊓ (H.map K.subtype).map (MulAut.conj g.val).toMonoidHom
  let into (x : A) : B := ⟨x.val.val,⟨x.val,x.property.1,rfl⟩,by
    obtain ⟨y,hy,eq⟩ := x.property.2
    exact ⟨y.val,⟨y,hy,rfl⟩,congrArg Subtype.val eq⟩⟩
  have inj : Function.Injective into := fun x y eq =>
    Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) eq))
  obtain ⟨x,hx,eq⟩ := am g.val (Infinite.of_injective into inj)
  exact (K.subtype_injective eq) ▸ hx

private theorem model_of_edgeless_tree {G V : Type} [Group G] [MulAction G V]
    {X : SimpleGraph V} (tree : X.IsTree) (empty : ¬ ∃ u v, X.Adj u v) (o : V)
    (model : VirtualFiniteSpecialModel (MulAction.stabilizer G o)) : VirtualFiniteSpecialModel G := by
  have one (v : V) : v=o := by
    obtain ⟨p⟩ := tree.connected v o
    cases p with
    | nil => rfl
    | cons e p => exact (empty ⟨_,_,e⟩).elim
  have eq : MulAction.stabilizer G o = ⊤ := by
    ext g
    exact ⟨fun _ => Subgroup.mem_top g,fun _ => one (g • o)⟩
  have mod : VirtualFiniteSpecialModel (↥(⊤ : Subgroup G)) := eq ▸ model
  exact model_transport Subgroup.topEquiv mod

set_option maxHeartbeats 3800000 in
theorem tree_combination_from_single_edge (combine : AlmostMalnormalSingleEdgeCombination) :
    AlmostMalnormalTreeCombination := by
  intro A G V T ambient group gen m C hyp f inj core X action tree moves safe compact periph models
  let _ : GroupLaw A := WNPlane.projectLaw A
  let D := wordDistance m
  have induction_step (n : ℕ) :
      ∀ {H S : Type} [Group H] (i : H→*A), Function.Injective i →
        (∃ Q, SetConvex D (i.range : Set A) Q) →
        ∀ (Y : SimpleGraph S) [MulAction H S], Y.IsTree →
        ∀ mv : WNPlane.TreeAction.Preserves H Y, WithoutInversions H Y →
        Cocompact (A := H) Y →
        (∀ x y, Y.Adj x y →
          let K := edgeGroup H x y
          (∃ P, SetConvex D (K.map i : Set A) P) ∧
          ∀ h : H, Infinite (K ⊓ K.map (MulAut.conj h).toMonoidHom : Subgroup H) → h ∈ K) →
        (∀ v : S, VirtualFiniteSpecialModel (MulAction.stabilizer H v)) →
        Nat.card (DirectedOrbit mv)=n → VirtualFiniteSpecialModel H := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H S native i hinj image Y smul connected mv no co conditions hasModels count
      let o := Classical.choice connected.connected.nonempty
      by_cases hasEdge : ∃ x y, Y.Adj x y
      · obtain ⟨x,y,xy⟩ := hasEdge
        let t := WNPlane.TreeAction.rooted connected o
        let a := WNPlane.TreeAction.action connected o mv
        have edge : t.Adj x y := (WNPlane.TreeAction.adjacency connected o _ _).mpr xy
        obtain ⟨chosen,_⟩ := endpoints t edge
        let F := layerForest a chosen
        have below : F≤Y := fun _ _ e => (WNPlane.TreeAction.adjacency connected o _ _).mp
          (contracted_subgraph t (outsideEdgeOrbit a chosen) e)
        have Fmoves : WNPlane.TreeAction.Preserves H F := layer_forest_moves a chosen
        have chosen_adj : Y.Adj chosen.val (t.parent chosen.val) :=
          (WNPlane.TreeAction.adjacency connected o _ _).mp (.inl ⟨chosen.property,rfl⟩)
        have rootSafe : NoInversion a := fun g x y e => no g
          ((WNPlane.TreeAction.adjacency connected o x y).mp e)
        let Z := layerGraph a chosen
        let _ := layerGraphAction a chosen
        obtain ⟨Q,qcore⟩ := image
        let i' := toMarkedHom i
        have qcore' : SetConvex D (i'.range : Set A) Q := qcore
        obtain ⟨U,ev,p,J,hyper,transfer⟩ :=
          marked_geometry_of_quasiconvex_embedding m C hyp i' hinj Q qcore'
        have read (K : Subgroup H) : i' '' (K : Set H) = (K.map i : Set A) := by
          ext z
          rfl
        have layerEdges (u v) (e : Z.Adj u v) :
            let L := edgeGroup H u v
            (∃ P, SetConvex D (L.map i : Set A) P) ∧
            ∀ h : H, Infinite (L ⊓ L.map (MulAut.conj h).toMonoidHom : Subgroup H) → h ∈ L := by
          obtain ⟨g,groups⟩ := layer_edge_stabilizer a chosen e
          have same : edgeGroup H u v=edgeGroup H (g • chosen.val) (g • t.parent chosen.val) := groups
          dsimp only
          rw [same]
          exact conditions _ _ (mv g chosen_adj)
        have layerQC (w : Vertex t (outsideEdgeOrbit a chosen)) : ∃ R, SetConvex D ((MulAction.stabilizer H w).map i : Set A) R := by
          rw [←read]
          apply (transfer (MulAction.stabilizer H w : Set H)).mp
          apply WNPlane.TreeAction.vertex_stabilizer_quasiconvex_of_tree_edges (edgeLayerAction a chosen) p J hyper w
            (layer_no_inversion a chosen rootSafe)
          intro u v ed
          apply (transfer (edgeGroup H u v : Set H)).mpr
          rw [read]
          exact (layerEdges u v ed).1
        have coLayer : Cocompact (A := H) Z :=
          layer_cocompact a chosen ⟨co.1,by
            obtain ⟨E,meet⟩ := co.2
            exact ⟨E,fun u v ed => meet u v ((WNPlane.TreeAction.adjacency connected o _ _).mp ed)⟩⟩
        refine combine m C hyp i hinj ⟨Q,qcore⟩ Z (is_tree (edgeLayer a chosen))
          (layer_graph_moves a chosen) (layer_without_inversions a chosen rootSafe) coLayer
          (layer_one_geometric_edge_orbit a chosen) layerEdges ?_
        · intro w
          let c := F.connectedComponentMk w.val
          have lc : MulAction.stabilizer H w = PartGroup Fmoves c := layer_vertex_stabilizer a chosen w
          rw [lc]
          let K := PartGroup Fmoves c
          let _ := forestComponentAction Fmoves c
          let j := i.comp K.subtype
          have size := forest_component_orbits_strict Fmoves c below mv co chosen_adj
            (chosen_not_in_layer_forest a chosen)
          have range : (j.range : Set A) = (K.map i : Set A) := by
            ext x
            constructor
            · rintro ⟨z,eq⟩
              exact ⟨z.val,z.property,eq⟩
            · rintro ⟨z,inside,eq⟩
              exact ⟨⟨z,inside⟩,eq⟩
          have lQC := layerQC w
          rw [lc,←range] at lQC
          refine ih _ (size.2.trans_eq count) j (hinj.comp K.subtype_injective) lQC c.toSimpleGraph
            (component_tree F Y connected below c) (forest_component_moves Fmoves c) ?_ size.1 ?_ ?_ rfl
          · intro k u v e first last
            exact no k.val (below e) (congrArg Subtype.val first) (congrArg Subtype.val last)
          · intro u v e
            let L := edgeGroup K u v
            have readGroup : L.map K.subtype = edgeGroup H u.val v.val :=
              forest_component_full_edge_stabilizer Fmoves c u v
            obtain ⟨qL,amL⟩ := conditions u.val v.val (below e)
            refine ⟨?_,almost_malnormal_of_subgroup_inclusion K L ?_⟩
            · change ∃ P, SetConvex D ((L.map (i.comp K.subtype)) : Set A) P
              rw [←Subgroup.map_map,readGroup]
              exact qL
            · rw [readGroup]
              exact amL
          · intro u
            let L := MulAction.stabilizer K u
            have evaluation : L.map K.subtype = MulAction.stabilizer H u.val :=
              forest_component_full_stabilizer Fmoves c u
            have model : VirtualFiniteSpecialModel (L.map K.subtype) := evaluation.symm ▸ hasModels u.val
            exact model_transport (L.equivMapOfInjective K.subtype K.subtype_injective).symm model
      · exact model_of_edgeless_tree connected hasEdge o (hasModels o)
  exact induction_step _ f inj core X tree moves safe compact periph models rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.tree_combination_from_single_edge
