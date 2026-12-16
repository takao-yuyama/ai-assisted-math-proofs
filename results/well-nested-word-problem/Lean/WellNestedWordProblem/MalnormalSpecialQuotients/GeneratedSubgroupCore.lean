import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSubtreeOrbitCore

/-! Finitely generated subgroups have connected cores in the
Bass–Serre tree with finitely many vertex and edge orbits.
The core can contain any preassigned finite set of vertices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section

variable {H V : Type} [Group H] [MulAction H V] {X : SimpleGraph V}

private theorem reachable_induced_along_walk (S : Set V) {x y : V} (p : X.Walk x y)
    (inside : ∀ z∈p.support,z∈S) (z : V) (atZ : z∈p.support) :
    (X.induce S).Reachable ⟨x,inside x (by simp)⟩ ⟨z,inside z atZ⟩ := by
  induction p with
  | @nil u =>
    have same : z=u := by simpa using atZ
    subst z
    exact .refl _
  | @cons x y w e t ih =>
    rw [Walk.support_cons,List.mem_cons] at atZ
    obtain rfl|seen := atZ
    · exact .refl _
    · have step : (X.induce S).Adj
          ⟨x,inside x (by simp)⟩ ⟨y,inside y (by simp)⟩ := e
      exact step.reachable.trans (ih (fun a ha=>inside a (List.mem_cons_of_mem _ ha)) seen)

theorem finite_connected_path_pool (connected : X.Connected) (o : V) (F : Finset V) :
    ∃ D : Finset V,(↑F : Set V)⊆(↑D : Set V) ∧
      ∃ h : o∈D,∀ v : D,(X.induce (↑D : Set V)).Reachable ⟨o,h⟩ v := by
  classical
  let p (x : F) := (connected.preconnected o x.val).some
  let D := insert o (F.attach.biUnion fun x=>(p x).support.toFinset)
  have root : o∈D := Finset.mem_insert_self ..
  have covered (u : F) (x : V) (atX : x∈(p u).support) : x∈D :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u,Finset.mem_attach _ _,List.mem_toFinset.mpr atX⟩)
  refine ⟨D,fun x hx=>covered ⟨x,hx⟩ x (by simp),root,?_⟩
  rintro ⟨x,hx⟩
  rcases Finset.mem_insert.mp hx with eq|hit
  · subst x
    exact .refl _
  · obtain ⟨u,_,atU⟩ := Finset.mem_biUnion.mp hit
    exact reachable_induced_along_walk (↑D : Set V) (p u) (covered u) x (List.mem_toFinset.mp atU)

theorem finitely_generated_tree_core [Group.FG H] (tree : X.IsTree)
    (moves : ∀ (h : H) {x y},X.Adj x y→X.Adj (h • x) (h • y))
    (o : V) (F : Finset V) :
    ∃ U : Set V,o∈U ∧ (↑F : Set V)⊆U ∧
      (∀ (h : H) (x : V),h • x∈U↔x∈U) ∧ (X.induce U).Preconnected ∧
      (∃ (I : Type) (_ : Finite I) (at_ : I→V),
        ∀ x∈U,∃ (i : I) (h : H),h • at_ i=x) ∧
      ∃ (J : Type) (_ : Finite J) (at_ : J→X.Dart),
        ∀ e : X.Dart,e.fst∈U→e.snd∈U→∃ (j : J) (h : H),h • (at_ j).fst=e.fst ∧ h • (at_ j).snd=e.snd := by
  classical
  obtain ⟨S,generated,finite⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let F' := F ∪ finite.toFinset.image (fun h=>h • o)
  obtain ⟨D,below,h,paths⟩ := finite_connected_path_pool tree.connected o F'
  have targets (h : H) (hs : h∈S) : h • o∈D :=
    below (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h,finite.mem_toFinset.mpr hs,rfl⟩))
  obtain ⟨U,inc,stable,connected,vertices,edges⟩ :=
    finite_subtree_orbit_core_of_path_pool moves tree o D h paths S generated targets
  exact ⟨U,inc h,fun x hx=>inc (below (Finset.mem_union_left _ hx)),stable,connected,vertices,edges⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finitely_generated_tree_core
