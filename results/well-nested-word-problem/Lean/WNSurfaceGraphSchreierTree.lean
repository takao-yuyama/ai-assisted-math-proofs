import WNSurfaceGraphTreeGauges
import WNPlaneRootedTreeAction
import Mathlib.GroupTheory.FreeGroup.Basic

/-! A tree of oriented generator edges on the sheets of a regular cover.
Both endpoints of a generator loop may coincide; such loops are kept out
of the tree and remain available as free generators. -/
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Spanning SimpleGraph
variable {X Q:Type} [Group Q] (π:FreeGroup X→*Q)

abbrev Edge (Q X:Type) := Q×X
def src (e:Edge Q X) := e.1
def dst (e:Edge Q X) := (π (FreeGroup.of e.2))⁻¹*e.1
def step (s t:Q) := ∃e:Edge Q X,(src e=s ∧ dst π e=t) ∨ (src e=t ∧ dst π e=s)
def graph : SimpleGraph Q where
  Adj s t := s≠t ∧ step π s t
  symm := ⟨fun _ _ ⟨ne,e,adj⟩=>⟨ne.symm,e,adj.symm⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem move (q:Q) (x:X) : (graph π).Reachable q ((π (FreeGroup.of x))⁻¹*q) := by
  by_cases h:q=(π (FreeGroup.of x))⁻¹*q
  · rw [←h]
  · exact (show (graph π).Adj _ _ from ⟨h,(q,x),Or.inl ⟨rfl,rfl⟩⟩).reachable

theorem accessible (g:FreeGroup X) (q:Q) : (graph π).Reachable q ((π g)⁻¹*q) := by
  induction g using FreeGroup.induction_on generalizing q with
  | one => simp
  | of x => exact move π q x
  | inv_of x ih =>
    simpa using (move π (π (FreeGroup.of x)*q) x).symm
  | mul g h ih jh => simpa [mul_assoc] using (ih q).trans (jh ((π g)⁻¹*q))

theorem connected (sur:Function.Surjective π) : (graph π).Connected := by
  refine ⟨fun q r=>?_⟩
  obtain ⟨g,hg⟩ := sur (q*r⁻¹)
  simpa [hg,mul_assoc] using accessible π g q

theorem exists_tree (sur:Function.Surjective π) :
    ∃t:Choice (src (Q:=Q) (X:=X)) (dst π),t.tree.root=1 := by
  obtain ⟨T,sub,ht⟩ := (connected π sur).exists_isTree_le
  let t := WNPlane.TreeAction.rooted ht 1
  have edge (q:Q) (h:q≠t.root) : ∃e:Edge Q X,
      (src e=t.parent q ∧ dst π e=q) ∨ (src e=q ∧ dst π e=t.parent q) := by
    have adj : T.Adj (t.parent q) q := (WNPlane.TreeAction.parent_spec ht 1 q h).1.symm
    exact (sub adj).2
  exact ⟨⟨t,fun q h=>(edge q h).choose,fun q h=>(edge q h).choose_spec⟩,rfl⟩

abbrev Tree := Choice (src (Q:=Q) (X:=X)) (dst π)
def generator (e:Edge Q X) : FreeGroup X := FreeGroup.of e.2
noncomputable def path (t:Tree π) : Q→FreeGroup X := gauge t generator

theorem path_root (t:Tree π) : path π t t.tree.root=1 := by
  rw [path,Spanning.gauge.eq_1]; simp

theorem path_image (t:Tree π) (root:t.tree.root=1) (q:Q) : π (path π t q)=q⁻¹ := by
  classical
  by_cases h:q=t.tree.root
  · subst q; rw [path_root,map_one,root,inv_one]
  · have ih := path_image t root (t.tree.parent q)
    have atEdge := congrArg π (gauge_bond t generator (t.bond q h) ⟨q,h,rfl⟩)
    change π (path π t (src _) * generator _) = π (path π t (dst π _)) at atEdge
    rw [map_mul] at atEdge
    let e := t.bond q h
    have geom : dst π e=(π (generator e))⁻¹*src e := rfl
    rcases t.joins q h with d|d
    · change src e=t.tree.parent q ∧ dst π e=q at d
      change π (path π t (src e))*π (generator e)=π (path π t (dst π e)) at atEdge
      rw [d.1,d.2,ih] at atEdge
      have loc : q=(π (generator e))⁻¹*t.tree.parent q := d.2.symm.trans (geom.trans (by rw [d.1]))
      exact atEdge.symm.trans (by simpa using congrArg (fun v:Q=>v⁻¹) loc.symm)
    · change src e=q ∧ dst π e=t.tree.parent q at d
      change π (path π t (src e))*π (generator e)=π (path π t (dst π e)) at atEdge
      rw [d.1,d.2,ih] at atEdge
      rw [←d.2,geom,d.1] at atEdge
      simpa using mul_right_cancel (by simpa using atEdge : π (path π t q)*π (generator e)=q⁻¹*π (generator e))
termination_by t.tree.height q
decreasing_by have l := t.tree.lower q h; omega

#print axioms exists_tree
#print axioms path_image
end WellNestedWordProblem.SurfaceGraph.Schreier
