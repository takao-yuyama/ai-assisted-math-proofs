import WellNestedWordProblem.RelativeSurfaceMaps.FiniteCorePruning
import WellNestedWordProblem.RelativeSurfaceMaps.FoldedLoopReduction
namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
variable {V E B:Type} (src dst:E→V)

private theorem leaf_at {v:V} (d:Germ src dst v) (sub:Subsingleton (Germ src dst v)):Nonempty (Leaf src dst):=by
  obtain ⟨⟨e,s⟩,at_v⟩:=d
  have only (f:E) (t:Bool) (h:initialEnd src dst (f,t)=v):(f,t)=(e,s):=
    congrArg Subtype.val (@Subsingleton.elim (Germ src dst v) sub ⟨_,h⟩ ⟨_,at_v⟩)
  have other (f:E) (ne:f≠e):src f≠v ∧ dst f≠v:=
    ⟨fun h=>ne (congrArg Prod.fst (only f true h)),fun h=>ne (congrArg Prod.fst (only f false h))⟩
  cases s
  · change dst e=v at at_v
    have diff:src e≠v:=fun h=>by cases congrArg Prod.snd (only e true h)
    exact ⟨⟨v,src e,diff,e,Or.inr ⟨rfl,at_v⟩,other⟩⟩
  · change src e=v at at_v
    have diff:dst e≠v:=fun h=>by cases congrArg Prod.snd (only e false h)
    exact ⟨⟨v,dst e,diff,e,Or.inl ⟨at_v,rfl⟩,other⟩⟩

private theorem isolated_loops (label:E→B) (v:V) (none:¬Nonempty (Germ src dst v)):
    loops src dst label v=⊥:=by
  apply le_antisymm _ bot_le
  rintro g ⟨p,h,rfl⟩
  cases p with
  | nil=>exact Subgroup.one_mem _
  | cons d p=>
    obtain ⟨first,_⟩:=(trace_cons ..).mp h
    exact (none ⟨⟨d,first.symm⟩⟩).elim

namespace CoreModel
variable {H:Subgroup (FreeGroup B)}
/-- Minimize the vertex count among cores satisfying a predicate
preserved by pruning. The result is leafless if the subgroup is
nontrivial. -/
theorem exists_leafless_preserving [Finite B] [DecidableEq B] (P : CoreModel H → Prop)
    (witness : ∃ M, P M) (keep : ∀ (M : CoreModel H) (L : Leaf M.src M.dst), P M → P (trim M L))
    (nontrivial : H ≠ ⊥) :
    ∃ M : CoreModel H, P M ∧ ∀ v, 2 ≤ degree M.src M.dst v := by
  classical
  let S (n : ℕ) : Prop := ∃ M : CoreModel H, P M ∧ Nat.card M.V = n
  have some_ : ∃ n, S n := witness.elim (fun M h => ⟨_, M, h, rfl⟩)
  obtain ⟨M, preserved, eq⟩ := Nat.find_spec some_
  refine ⟨M, preserved, fun v => ?_⟩
  by_contra fail
  have small : Nat.card (Germ M.src M.dst v) ≤ 1 := by
    change ¬ 2 ≤ Nat.card (Germ M.src M.dst v) at fail
    omega
  by_cases nonempty : Nonempty (Germ M.src M.dst v)
  · obtain ⟨d⟩ := nonempty
    obtain ⟨L⟩ := leaf_at M.src M.dst d (Finite.card_le_one_iff_subsingleton.mp small)
    have minimal := Nat.find_min' some_
      (show S (Nat.card (trim M L).V) from ⟨_, keep M L preserved, rfl⟩)
    rw [← eq] at minimal
    exact (Nat.not_le_of_gt (trim_smaller M L)) minimal
  · have trivial := isolated_loops M.src M.dst M.label v nonempty
    have path := gauge_path M.src M.dst M.label M.tree v
    have transport := change_base M.src M.dst M.label path
    rw [trivial, Subgroup.map_bot] at transport
    apply nontrivial
    rw [← M.image, loop_group, ← transport, Subgroup.map_bot]

theorem exists_leafless [Finite B] [DecidableEq B] (fg : H.FG) (nontrivial : H ≠ ⊥) :
    ∃ M : CoreModel H, ∀ v, 2 ≤ degree M.src M.dst v := by
  obtain ⟨M, _, local_⟩ := exists_leafless_preserving (H := H) (fun _ => True)
    ((exists_initial fg).elim (fun M => ⟨M, trivial⟩)) (fun _ _ _ => trivial) nontrivial
  exact ⟨M, local_⟩

theorem lifts [DecidableEq B] (M:CoreModel H) {g:FreeGroup B}
    (member:M.offset*g*M.offset⁻¹∈H):
    Route M.src M.dst M.label M.tree.tree.root M.tree.tree.root g.toWord:=by
  have inside:g∈(embedding (l:=M.label) M.tree).range:=by
    have imageMember:=M.image.ge member
    obtain ⟨k,h,eq⟩:=imageMember
    have cancel:(MulAut.conj M.offset) k=(MulAut.conj M.offset) g:=eq
    exact (MulAut.conj M.offset).injective cancel ▸ h
  rw [loop_group] at inside
  exact reduced_loop _ _ _ M.folded _ _ inside

#print axioms exists_leafless
#print axioms lifts
end CoreModel
end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.CoreModel.exists_leafless_preserving
