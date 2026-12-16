import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentTreeStabilizers

/-! A connected finite pool of paths through the generators,
together with any prescribed finite set of vertices, gives
a subtree with finite vertex and edge orbit banks. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section

variable {H V : Type} [Group H] [MulAction H V] {X : SimpleGraph V}
variable (moves : ∀ (h : H) {x y},X.Adj x y→X.Adj (h • x) (h • y))

private def translatedPoolGraph (F : Finset V) : SimpleGraph V where
  Adj x y := X.Adj x y ∧ ∃ h : H,∃ u∈F,∃ v∈F,h • u=x ∧ h • v=y
  symm := ⟨by
    rintro x y ⟨edge,h,u,hu,v,hv,left,right⟩
    exact ⟨edge.symm,h,v,hv,u,hu,right,left⟩⟩
  loopless := ⟨fun x h=>h.1.ne rfl⟩

include moves in
private theorem translated_pool_moves (F : Finset V) (g : H)
    {x y : V} (e : (translatedPoolGraph (H:=H) (X:=X) F).Adj x y) :
    (translatedPoolGraph (H:=H) (X:=X) F).Adj (g • x) (g • y) := by
  obtain ⟨edge,h,u,hu,v,hv,left,right⟩ := e
  exact ⟨moves g edge,g*h,u,hu,v,hv,by rw [mul_smul,left],by rw [mul_smul,right]⟩

private theorem unique_tree_edge_is_in_subgraph (tree : X.IsTree) {Y : SimpleGraph V}
    (inc : Y≤X) {x y : V} (adj : X.Adj x y) (reach : Y.Reachable x y) : Y.Adj x y := by
  classical
  let p := reach.some.toPath
  let f : Y→g X := ⟨id,fun {_ _} e=>inc e⟩
  have prep : (p.val.map f).IsPath := (Walk.isPath_map_iff_of_injective
    (show Function.Injective f from Function.injective_id)).mpr p.property
  have simple : (Walk.cons adj (.nil : X.Walk y y)).IsPath := by
    rw [Walk.isPath_def]
    simp [adj.ne]
  have same := (tree.existsUnique_path x y).unique prep simple
  have len : p.val.length=1 := by
    have read := congrArg Walk.length same
    simpa using read
  have step := p.val.adj_getVert_succ (i:=0) (by omega)
  rwa [p.val.getVert_zero,show p.val.getVert 1=y from len ▸ p.val.getVert_length] at step

include moves in
theorem finite_subtree_orbit_core_of_path_pool (tree : X.IsTree) (o : V)
    (F : Finset V) (root : o∈F)
    (paths : ∀ (v : F),(X.induce (↑F : Set V)).Reachable ⟨o,root⟩ v)
    (S : Set H) (generates : Subgroup.closure S=⊤)
    (targets : ∀ h∈S,h • o∈F) :
    ∃ U : Set V,(↑F : Set V)⊆U ∧
      (∀ (h : H) (x : V),h • x∈U↔x∈U) ∧ (X.induce U).Preconnected ∧
      (∃ (I : Type) (_ : Finite I) (at_ : I→V),
        ∀ x∈U,∃ (i : I) (h : H),h • at_ i=x) ∧
      ∃ (J : Type) (_ : Finite J) (at_ : J→X.Dart),
        ∀ e : X.Dart,e.fst∈U→e.snd∈U→∃ (j : J) (h : H),h • (at_ j).fst=e.fst ∧ h • (at_ j).snd=e.snd := by
  classical
  let Y := translatedPoolGraph (H:=H) (X:=X) F
  let U := {x : V | ∃ (h : H) (u : F),h • u.val=x}
  have fromF : (↑F : Set V)⊆U := fun x hx=>⟨1,⟨x,hx⟩,one_smul H x⟩
  have stable (h : H) (x : V) : h • x∈U ↔ x∈U := by
    constructor
    · rintro ⟨k,u,read⟩
      exact ⟨h⁻¹*k,u,by rw [mul_smul,read,inv_smul_smul]⟩
    · rintro ⟨k,u,rfl⟩
      exact ⟨h*k,u,mul_smul ..⟩
  have poolReach (x : F) : Y.Reachable o x.val := by
    let walk : (X.induce (↑F : Set V))→g Y := ⟨Subtype.val,by
      intro a b e
      exact ⟨e,1,a.val,a.property,b.val,b.property,one_smul _ _,one_smul _ _⟩⟩
    exact ⟨(paths x).some.map walk⟩
  have orbitReach (h : H) : Y.Reachable o (h • o) := by
    let P : Subgroup H := {
      carrier := {g | Y.Reachable o (g • o)}
      one_mem' := by
        change Y.Reachable o ((1 : H) • o)
        simpa only [one_smul] using (SimpleGraph.Reachable.refl o : Y.Reachable o o)
      mul_mem' := by
        intro g k a b
        let f : Y→g Y := ⟨(g • ·),fun {_ _}=>translated_pool_moves moves F g⟩
        exact a.trans (by rw [mul_smul]; exact ⟨b.some.map f⟩)
      inv_mem' := by
        intro g a
        let f : Y→g Y := ⟨(g⁻¹ • ·),fun {_ _}=>translated_pool_moves moves F g⁻¹⟩
        have p : Y.Reachable (g⁻¹ • o) (g⁻¹ • (g • o)) := ⟨a.some.map f⟩
        rw [inv_smul_smul] at p
        exact p.symm }
    have all : Subgroup.closure S≤P :=
      (Subgroup.closure_le _).mpr (fun g hg=>poolReach ⟨g • o,targets g hg⟩)
    exact all (generates.symm ▸ Subgroup.mem_top h)
  have allReach (x : V) (hx : x∈U) : Y.Reachable o x := by
    obtain ⟨h,u,rfl⟩ := hx
    let f : Y→g Y := ⟨(h • ·),fun {_ _}=>translated_pool_moves moves F h⟩
    exact (orbitReach h).trans ⟨(poolReach u).some.map f⟩
  let J := {p : F×F // X.Adj p.1.val p.2.val}
  let j (k : J) : X.Dart := ⟨(k.val.1.val,k.val.2.val),k.property⟩
  refine ⟨U,fromF,stable,?_ ,⟨F,inferInstance,Subtype.val,fun x hx=>?_⟩,J,inferInstance,j,?_⟩
  · intro x y
    let f : Y→g X.induce U := ⟨fun v=>if h : v∈U then ⟨v,h⟩ else ⟨o,fromF root⟩,by
      intro v w h
      obtain ⟨edge,g,u,hu,z,hz,rfl,rfl⟩ := h
      simp only [dite_eq_left (show g • u∈U from ⟨g,⟨u,hu⟩,rfl⟩),
        dite_eq_left (show g • z∈U from ⟨g,⟨z,hz⟩,rfl⟩)]
      exact edge⟩
    have fromX : f x.val=x := by simp [f,x.property]
    have toY : f y.val=y := by simp [f,y.property]
    exact ⟨(((allReach x.val x.property).symm.trans (allReach y.val y.property)).some.map f).copy fromX toY⟩
  · obtain ⟨h,u,read⟩ := hx
    exact ⟨u,h,read⟩
  · intro e first last
    have sub : Y≤X := by intro x y h; exact h.1
    have yes := unique_tree_edge_is_in_subgraph tree sub e.adj
      ((allReach _ first).symm.trans (allReach _ last))
    obtain ⟨_,h,u,hu,v,hv,left,right⟩ := yes
    have linked : X.Adj u v := by
      have adj := moves h⁻¹ (left.symm ▸ right.symm ▸ e.adj)
      rwa [inv_smul_smul,inv_smul_smul] at adj
    exact ⟨⟨(⟨u,hu⟩,⟨v,hv⟩),linked⟩,h,left,right⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_subtree_orbit_core_of_path_pool
