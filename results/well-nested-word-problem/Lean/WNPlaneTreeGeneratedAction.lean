import WNPlaneTreeColorAction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! A finitely generated group acting on a tree has an invariant subtree with
finitely many vertex and edge orbits. The union of translates of a finite
subtree containing a generator orbit is connected by induction on words. -/
namespace WNPlane.TreeAction
open SimpleGraph
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] [MulAction G V] {X:SimpleGraph V}

def span (B:Finset V) : SubMulAction G V where
  carrier := {x | ∃g:G,∃b∈B,g•b=x}
  smul_mem' g := by rintro _ ⟨h,b,hb,rfl⟩; exact ⟨g*h,b,hb,mul_smul g h b⟩

/-- An invariant subtree can include any specified finite set of vertices
and still have finitely many vertex and directed edge orbits. -/
theorem finite_orbit_subtree_containing [Group.FG G] (tree : X.IsTree) (pres : Preserves G X)
    (o : V) (anchors : Finset V) :
    ∃ Y : SubMulAction G V,(↑anchors : Set V)⊆Y ∧ o∈Y ∧
      let W := X.induce (Y : Set V)
      W.IsTree ∧ (∃ vs : List Y, ∀ x, ∃ v ∈ vs, ∃ g : G, g • v = x) ∧
        ∃ es : List W.Dart, ∀ u v, W.Adj u v →
          ∃ e ∈ es, ∃ g : G, g • e.fst = u ∧ g • e.snd = v := by
  classical
  obtain ⟨S,gen⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp (inferInstance:Group.FG G))
  let small := insert o (S.image (fun g:G => g•o)∪anchors)
  have ho : o∈small := Finset.mem_insert_self ..
  obtain ⟨B,wide,conn⟩ := X.extend_finset_to_connected tree.connected.preconnected ⟨o,ho⟩
  let Y := span (G:=G) B
  let W := X.induce (Y:Set V)
  let send (g:G) (v:B) : Y := ⟨g•v.val,g,v.val,v.property,rfl⟩
  let root : Y := ⟨o,1,o,wide ho,one_smul G o⟩
  let R : SimpleGraph Y := {
    Adj := fun u v => ∃ (g : G) (b c : B), X.Adj b.val c.val ∧ send g b = u ∧ send g c = v
    symm := ⟨fun _ _ ⟨g,b,c,e,h,k⟩ => ⟨g,c,b,e.symm,k,h⟩⟩
    loopless := ⟨fun u ⟨g,b,c,e,h,k⟩ =>
      (pres g e).ne (congrArg Subtype.val (h.trans k.symm))⟩ }
  have le : R ≤ W := by
    rintro _ _ ⟨g,b,c,e,rfl,rfl⟩
    exact pres g e
  let hom (g:G) : X.induce (B:Set V) →g R := ⟨send g,fun e => ⟨g,_,_,e,rfl,rfl⟩⟩
  have reach (g:G) (v:B) : R.Reachable (g•root) (send g v) := (conn ⟨o,wide ho⟩ v).map (hom g)
  let equiv (g:G) : R →g R := ⟨(g•·),by
    rintro _ _ ⟨h,b,c,e,rfl,rfl⟩
    exact ⟨g*h,b,c,e,Subtype.ext (mul_smul g h _),Subtype.ext (mul_smul g h _)⟩⟩
  have go (g:G) : R.Reachable root (g•root) := by
    have member : g∈Submonoid.closure (S:Set G) := gen ▸ Submonoid.mem_top g
    induction member using Submonoid.closure_induction with
    | mem x hx =>
      have sx : x•o∈B := wide (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
      have e : send 1 ⟨x•o,sx⟩=x•root := Subtype.ext (one_smul G _)
      simpa only [one_smul,e] using reach 1 ⟨x•o,sx⟩
    | one => rw [one_smul]
    | mul x y _ _ hx hy =>
      have move : R.Reachable (x•root) (x•(y•root)) := hy.map (equiv x)
      rw [mul_smul]; exact hx.trans move
  have comm : R.Connected := by
    have one (y:Y) : R.Reachable root y := by
      obtain ⟨g,b,hb,e⟩ := y.property
      have v : send g ⟨b,hb⟩=y := Subtype.ext e
      exact v ▸ (go g).trans (reach g ⟨b,hb⟩)
    let _ : Nonempty Y := ⟨root⟩
    exact ⟨fun x y => (one x).symm.trans (one y)⟩
  let _ : Nonempty Y := comm.nonempty
  have treeW : W.IsTree := ⟨⟨fun u v => (comm u v).mono le⟩,tree.isAcyclic.induce _⟩
  have maximal := (treeW.connected.maximal_le_isAcyclic_iff_isTree le).mpr
    ⟨comm,treeW.isAcyclic.anti le⟩
  have allEdges : W ≤ R := maximal.le_of_ge ⟨le_rfl,treeW.isAcyclic⟩ le
  let base (v:B) : Y := ⟨v.val,1,v.val,v.property,one_smul G v.val⟩
  have cover (y:Y) : ∃v∈B.attach.toList.map base,∃g:G,g•v=y := by
    obtain ⟨g,b,hb,eq⟩ := y.property
    exact ⟨base ⟨b,hb⟩,List.mem_map.mpr ⟨⟨b,hb⟩,by simp,rfl⟩,g,Subtype.ext eq⟩
  have carries (v : V) (hv : v∈anchors) : v∈Y :=
    ⟨1,v,wide (Finset.mem_insert_of_mem (Finset.mem_union_right _ hv)),one_smul G v⟩
  refine ⟨Y,carries,root.property,treeW,⟨_,cover⟩,?_⟩
  let Xb := X.induce (B : Set V)
  let _ : DecidableRel Xb.Adj := Classical.decRel _
  let baseEdge (e : Xb.Dart) : W.Dart := ⟨(base e.fst,base e.snd),e.adj⟩
  refine ⟨Finset.univ.toList.map baseEdge,fun u v edge => ?_⟩
  obtain ⟨g,b,c,h,rfl,rfl⟩ := allEdges edge
  let e : Xb.Dart := ⟨(b,c),h⟩
  exact ⟨baseEdge e,List.mem_map.mpr ⟨e,by simp,rfl⟩,g,rfl,rfl⟩

/-- The invariant induced subtree comes with finite lists of representatives
for its vertices and its oriented edges. -/
theorem finite_orbit_subtree [Group.FG G] (tree : X.IsTree) (pres : Preserves G X) :
    ∃ Y : SubMulAction G V, let W := X.induce (Y : Set V)
      W.IsTree ∧ (∃ vs : List Y, ∀ x, ∃ v ∈ vs, ∃ g : G, g • v = x) ∧
        ∃ es : List W.Dart, ∀ u v, W.Adj u v →
          ∃ e ∈ es, ∃ g : G, g • e.fst = u ∧ g • e.snd = v := by
  let o := tree.connected.nonempty.some
  obtain ⟨Y,_,_,treeY,vertices,edges⟩ := finite_orbit_subtree_containing tree pres o ∅
  exact ⟨Y,treeY,vertices,edges⟩

theorem finitely_generated_action [Group.FG G] (tree:X.IsTree) (pres:Preserves G X)
    (stab:∀v:V,{g:G | g•v=v}.Finite) : ∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨Y,treeW,cover,_⟩ := finite_orbit_subtree tree pres
  have finite (v:Y) : {g:G | g•v=v}.Finite := (stab v.val).subset (fun _ e => congrArg Subtype.val e)
  exact virtually_free_of_action treeW (fun g _ _ e => pres g e) cover finite

#print axioms finite_orbit_subtree
#print axioms finitely_generated_action
end WNPlane.TreeAction
