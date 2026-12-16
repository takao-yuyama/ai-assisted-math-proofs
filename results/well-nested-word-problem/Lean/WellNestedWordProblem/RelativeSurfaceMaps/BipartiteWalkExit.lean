import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteDeletion

/-! Exit paths at a split vertex, and incidence maps after edge deletion. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

open SimpleGraph

variable {L R D : Type} (B : BipartiteIncidence L R D)

/-- The first physical edge of a path out of a left vertex, with
the remaining walk avoiding the vertex it has just left. -/
structure ExitPath (remove : D) (v : L) (finish : L ⊕ R) where
  port : D
  kept : port ≠ remove
  based : B.left port = v
  tail : (B.without remove).graph.Walk (.inr (B.right port)) finish
  avoids : Sum.inl v ∉ tail.support

theorem exists_exitPath (remove : D) {v : L} {finish : L ⊕ R}
    (route : (B.without remove).graph.Reachable (.inl v) finish)
    (different : finish ≠ .inl v) : Nonempty (B.ExitPath remove v finish) := by
  classical
  let p := route.some.toPath
  have simple := p.property
  generalize p.val = walk at simple
  clear p
  cases walk with
  | nil => exact (different rfl).elim
  | @cons _ n _ adj tail =>
    have edge : ∃ d : {a : D // a ≠ remove},
        (Sum.inl (B.left d.val) = (Sum.inl v : L ⊕ R) ∧ Sum.inr (B.right d.val) = n) ∨
        (Sum.inl (B.left d.val) = n ∧ Sum.inr (B.right d.val) = (Sum.inl v : L ⊕ R)) := adj.2
    obtain ⟨d, ⟨base, finish⟩ | ⟨_, impossible⟩⟩ := edge
    · refine ⟨⟨d.val, d.property, Sum.inl.inj base, tail.copy finish.symm rfl, ?_⟩⟩
      rw [Walk.support_copy]
      have unique := simple.support_nodup
      rw [Walk.support_cons] at unique
      exact (List.nodup_cons.mp unique).1
    · exact (Sum.inr_ne_inl impossible).elim

namespace Map

variable {B} {L' R' D' : Type} {B' : BipartiteIncidence L' R' D'} (M : Map B B')

/-- Delete every preimage of a physical edge in the target. -/
def withoutImage (d : D') : BipartiteIncidence L R {a : D // M.edge a ≠ d} :=
  ⟨B.left ∘ Subtype.val, B.right ∘ Subtype.val⟩

def withoutMap (d : D') : Map (M.withoutImage d) (B'.without d) where
  left := M.left
  right := M.right
  edge a := ⟨M.edge a.val, a.property⟩
  left_edge a := M.left_edge a.val
  right_edge a := M.right_edge a.val

theorem withoutMap_edge_surjective (onto : Function.Surjective M.edge) (d : D') :
    Function.Surjective (M.withoutMap d).edge := by
  intro a
  obtain ⟨b, image⟩ := onto a.val
  exact ⟨⟨b, fun h => a.property (image.symm.trans h)⟩, Subtype.ext image⟩

theorem withoutImage_le (e : D) : (M.withoutImage (M.edge e)).graph ≤ (B.without e).graph := by
  intro x y adj
  obtain ⟨ne, d, ends⟩ := adj
  exact ⟨ne, ⟨d.val, fun same => d.property (congrArg M.edge same)⟩, ends⟩

/-- Lift a walk using connected fibres on each side at the vertices visited. -/
theorem reachable_along_sides (onto : Function.Surjective M.edge)
    {x y : L' ⊕ R'} (p : B'.graph.Walk x y)
    (left : ∀ {l m}, M.left l = M.left m → (Sum.inl (M.left l) : L' ⊕ R') ∈ p.support →
      B.graph.Reachable (.inl l) (.inl m))
    (right : ∀ {r s}, M.right r = M.right s → (Sum.inr (M.right r) : L' ⊕ R') ∈ p.support →
      B.graph.Reachable (.inr r) (.inr s))
    {u v : L ⊕ R} (near : M.node u = x) (far : M.node v = y) : B.graph.Reachable u v := by
  apply M.reachable_along onto p _ near far
  intro n used a b ha hb
  have same := ha.trans hb.symm
  rcases a with l | r <;> rcases b with m | s
  · change (Sum.inl (M.left l) : L' ⊕ R') = n at ha
    exact left (Sum.inl.inj same) (by simpa only [← ha] using used)
  · exact (Sum.inl_ne_inr same).elim
  · exact (Sum.inr_ne_inl same).elim
  · change (Sum.inr (M.right r) : L' ⊕ R') = n at ha
    exact right (Sum.inr.inj same) (by simpa only [← ha] using used)

end Map
end WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.exists_exitPath
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.Map.reachable_along_sides
