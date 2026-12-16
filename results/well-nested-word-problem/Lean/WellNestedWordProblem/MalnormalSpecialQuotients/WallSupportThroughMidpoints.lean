import WellNestedWordProblem.MalnormalSpecialQuotients.WallIncidenceOrbitBanks

/-! Compressing a walk between primary vertices removes the
midpoints and retains exactly the original primary support
needed to prove connectedness on the unsubdivided tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph
noncomputable section

variable {V M : Type} {X : SimpleGraph V} {Y : SimpleGraph (V⊕M)}
variable (left : ∀ v {u},Y.Adj (.inl v) u → ∃ m,u=.inr m)
variable (right : ∀ m {u},Y.Adj (.inr m) u → ∃ v,u=.inl v)
variable (bypass : ∀ {x y m},Y.Adj (.inl x) (.inr m) → Y.Adj (.inr m) (.inl y) →
  x=y ∨ X.Adj x y)

include left right bypass in
theorem compress_walk_through_midpoints {u v : V} (p : Y.Walk (.inl u) (.inl v)) :
    ∃ q : X.Walk u v,∀ x∈q.support,Sum.inl x∈p.support := by
  have solve (n : ℕ) :
      ∀ u v (p : Y.Walk (.inl u) (.inl v)),p.length≤n →
        ∃ q : X.Walk u v,∀ x∈q.support,Sum.inl x∈p.support := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v p size
      cases p with
      | nil => exact ⟨.nil,by simp⟩
      | @cons _ k _ step tail =>
        obtain ⟨m,rfl⟩ := left u step
        cases tail with
        | @cons _ k _ step' rest =>
          obtain ⟨z,rfl⟩ := right m step'
          have less : rest.length<n := by
            change (Walk.cons step (Walk.cons step' rest)).length≤n at size
            simp only [Walk.length_cons] at size
            omega
          obtain ⟨q,inside⟩ := ih rest.length less z v rest le_rfl
          rcases bypass step step' with same|edge
          · subst z
            exact ⟨q,fun x hx=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inside x hx))⟩
          · refine ⟨Walk.cons edge q,?_⟩
            intro x hx
            rw [Walk.support_cons,List.mem_cons] at hx
            rcases hx with rfl|away
            · simp
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inside x away))
  exact solve p.length u v p le_rfl

include left right bypass in
theorem wall_primary_support_has_paths
    {W : V⊕M → Type} (F : WallMatches Y W) (w : GlobalWall F) :
    ∀ u,Sum.inl u∈wallVertices F w → ∀ v,Sum.inl v∈wallVertices F w →
      ∃ p : X.Walk u v,p.IsPath ∧ ∀ x∈p.support,Sum.inl x∈wallVertices F w := by
  classical
  intro u uIn v vIn
  obtain ⟨p,_,stay⟩ := wall_vertices_have_paths F w _ uIn _ vIn
  obtain ⟨q,read⟩ := compress_walk_through_midpoints left right bypass p
  exact ⟨q.bypass,q.bypass_isPath,fun x hx=>stay _ (read x (q.support_bypass_subset_support hx))⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.wall_primary_support_has_paths
