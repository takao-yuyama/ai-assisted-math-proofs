import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Finite joint stabilizers of distinct incident edges imply
that each edge group is almost malnormal. Three fixed vertices
include a pair at distance at least two, and their entire path
is fixed. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section

variable {A V : Type} [Group A] [MulAction A V] {X : SimpleGraph V}

theorem fixed_tree_path_vertices (tree : X.IsTree)
    (moves : ∀ (g : A) {x y},X.Adj x y → X.Adj (g • x) (g • y))
    (g : A) {x y : V} (p : X.Walk x y) (path : p.IsPath)
    (left : g • x=x) (right : g • y=y) (i : ℕ) : g • p.getVert i=p.getVert i := by
  let f : X→g X := ⟨(g • ·),fun {_ _}=>moves g⟩
  let q := (p.map f).copy left right
  have qPath : q.IsPath := by
    change ((p.map f).copy left right).IsPath
    rw [Walk.isPath_copy]
    exact (Walk.isPath_map_iff_of_injective (show Function.Injective f from MulAction.injective g)).mpr path
  have same : q=p := (tree.existsUnique_path x y).unique qPath path
  have read : q.getVert i=g • p.getVert i := by
    simp only [q,Walk.getVert_copy,Walk.getVert_map]
    rfl
  exact read.symm.trans (congrArg (fun w : X.Walk x y=>w.getVert i) same)

theorem almost_malnormal_from_finite_incident_stabilizers (tree : X.IsTree)
    (moves : ∀ (g : A) {x y},X.Adj x y → X.Adj (g • x) (g • y))
    (no : WithoutInversions A X)
    (incident : ∀ {u v w},X.Adj v u → X.Adj v w → u≠w →
      Finite (edgeGroup A v u⊓edgeGroup A v w : Subgroup A))
    {u v : V} (edge : X.Adj u v) (g : A)
    (large : Infinite (edgeGroup A u v⊓(edgeGroup A u v).map (MulAut.conj g).toMonoidHom : Subgroup A)) :
    g∈edgeGroup A u v := by
  by_contra notFix
  have moved : ∃ w : V,(w=g • u ∨ w=g • v) ∧ w≠u ∧ w≠v := by
    by_cases atU : g • u=u
    · have offV : g • v≠v := fun h=>notFix ⟨atU,h⟩
      have offU : g • v≠u := fun h=>edge.ne ((MulAction.injective g) (atU.trans h.symm))
      exact ⟨g • v,.inr rfl,offU,offV⟩
    · by_cases swapU : g • u=v
      · have offU : g • v≠u := fun h=>no g edge swapU h
        have offV : g • v≠v := fun h=>edge.ne ((MulAction.injective g) (swapU.trans h.symm))
        exact ⟨g • v,.inr rfl,offU,offV⟩
      · exact ⟨g • u,.inl rfl,atU,swapU⟩
  obtain ⟨w,wFrom,wu,wv⟩ := moved
  have far : ∃ a : V,(a=u ∨ a=v) ∧ a≠w ∧ ¬X.Adj a w := by
    by_cases near : X.Adj u w
    · refine ⟨v,.inr rfl,wv.symm,fun other=>?_⟩
      have a : X.dist w u=1 := dist_eq_one_iff_adj.mpr near.symm
      have b : X.dist w v=1 := dist_eq_one_iff_adj.mpr other.symm
      rcases tree.dist_eq_dist_add_one_of_adj w edge with h|h <;> omega
    · exact ⟨u,.inl rfl,wu.symm,near⟩
  obtain ⟨a,atA,ne,apart⟩ := far
  obtain ⟨p,path,length⟩ := tree.connected.exists_path_of_dist a w
  have enough : 2≤p.length := by
    have nz : X.dist a w≠0 := fun h=>ne ((tree.connected a w).dist_eq_zero_iff.mp h)
    have no1 : X.dist a w≠1 := fun h=>apart (dist_eq_one_iff_adj.mp h)
    omega
  have first : X.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (i:=0) (by omega)
  have second : X.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (i:=1) (by omega)
  have distinct : p.getVert 0≠p.getVert 2 := fun e=> (by decide : (0:ℕ)≠2)
    (path.getVert_injOn (show 0≤p.length by omega) enough e)
  let S := edgeGroup A u v⊓(edgeGroup A u v).map (MulAut.conj g).toMonoidHom
  let T := edgeGroup A (p.getVert 1) (p.getVert 0)⊓edgeGroup A (p.getVert 1) (p.getVert 2)
  let _ : Finite T := incident first.symm second distinct
  let into (h : S) : T := ⟨h.val,by
    have left : h.val • a=a := by
      rcases atA with rfl|rfl
      · exact h.property.1.1
      · exact h.property.1.2
    have translate : h.val∈edgeGroup A (g • u) (g • v) := by
      rw [edge_group_translate]
      exact h.property.2
    have right : h.val • w=w := by
      rcases wFrom with rfl|rfl
      · exact translate.1
      · exact translate.2
    have keeps i := fixed_tree_path_vertices tree (fun b {_ _}=>moves b) h.val p path left right i
    exact ⟨⟨keeps 1,keeps 0⟩,⟨keeps 1,keeps 2⟩⟩⟩
  have inj : Function.Injective into := by
    intro a b eq
    apply Subtype.ext
    change (into a).val=(into b).val
    exact congrArg (fun z : T=>z.val) eq
  exact (not_finite_iff_infinite.mpr large) (Finite.of_injective into inj)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.almost_malnormal_from_finite_incident_stabilizers
