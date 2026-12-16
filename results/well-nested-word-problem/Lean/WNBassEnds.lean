import WNBassAlternatives
import WNEndsFromSeparation

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree MullerSchupp.NestedWallTree MullerSchupp.CayleyCutWalls MullerSchupp.CenterGeometry WellNestedWordProblem.ResidualFreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G} {k:ℕ}

private def wallStab (C:Chosen ev k) (w:Wall C) : Subgroup G where
  carrier := {g:G | pull (invariant C) g w=w}
  one_mem' := pull_one _ _
  mul_mem' {g h} hg hh := (pull_mul _ g h w).trans (by rw [show pull (invariant C) g w=w from hg]; exact hh)
  inv_mem' {g} hg := by
    have e := pull_restore (invariant C) g w
    rw [show pull (invariant C) g w=w from hg] at e; exact e

private theorem wall_free (m:Marking ev) (nt:∀g:G,IsOfFinOrder g→ g=1) (C:Chosen ev k) (w:Wall C)
    (g:G) (h:pull (invariant C) g w=w) : g=1 := by
  classical
  let S := wallStab C w
  obtain ⟨gs,inc⟩ := finite_wall_stabilizer C m w
  have fin : (S:Set G).Finite := gs.finite_toSet.subset (fun x hx=>inc x hx)
  let _ : Finite S := fin.to_subtype
  let x:S := ⟨g,h⟩
  obtain ⟨n,pos,unit⟩ := (isOfFinOrder_of_finite x).exists_pow_eq_one
  exact nt g (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val unit⟩)

theorem wall_action (m:Marking ev) (nt:∀g:G,IsOfFinOrder g→ g=1) (C:Chosen ev k) :
    NoInversion (action (invariant C)) ∧ EdgeFree (action (invariant C)) := by
  let A := action (invariant C)
  have faithful (e:Edge (tree (system C))) (g:G) (eq:A.onEdge g e=e ∨ A.onEdge g e=e.rev) : g=1 := by
    obtain ⟨w,ed⟩ := (flip_iff (system C) ..).mpr e.edge
    have moved := moved_flip (invariant C) g ed
    have again : FlipsAt (system C) e.src e.dst (pull (invariant C) g⁻¹ w) := by
      rcases eq with straight|rev
      · change FlipsAt _ (A.onEdge g e).src (A.onEdge g e).dst _ at moved
        rwa [straight] at moved
      · change FlipsAt _ (A.onEdge g e).src (A.onEdge g e).dst _ at moved
        rw [rev] at moved
        exact ⟨moved.1.symm,fun j neq=>(moved.2 j neq).symm⟩
    have fixed : pull (invariant C) g⁻¹ w=w := by
      by_contra ne
      exact again.1 (ed.2 _ ne)
    exact inv_eq_one.mp (wall_free m nt C w g⁻¹ fixed)
  refine ⟨?_,fun g e eq=>faithful e g (Or.inl eq)⟩
  intro g x y adj gx gy
  let e : Edge (tree (system C)) := ⟨x,y,adj⟩
  have unit := faithful e g (Or.inr (Edge.ext gx gy))
  have equal : x=y := (act_one A x).symm.trans (unit ▸ gx)
  obtain ⟨w,off,_⟩ := (flip_iff (system C) ..).mpr adj
  exact off (congrArg (fun v:Vertex (system C)=>v.ori w) equal)

theorem one_ended_or_cyclic (m:Marking ev) (nt:∀g:G,IsOfFinOrder g→ g=1)
    (indecomp:Indecomposable G) : WellNestedWordProblem.Geometry.RayBoundary.OneEnded ev ∨ Nonempty (Multiplicative ℤ≃*G) := by
  by_cases h:WellNestedWordProblem.Geometry.RayBoundary.OneEnded ev
  · exact Or.inl h
  · obtain ⟨k,moves⟩ := WellNestedWordProblem.EndsEssentialTree.tree_of_not_one_ended m h
    obtain ⟨no,free⟩ := wall_action m nt (MullerSchupp.Structure.selected m k)
    exact Or.inr (cyclic no free indecomp moves)

#print axioms one_ended_or_cyclic
end WellNestedWordProblem.BassSerre
