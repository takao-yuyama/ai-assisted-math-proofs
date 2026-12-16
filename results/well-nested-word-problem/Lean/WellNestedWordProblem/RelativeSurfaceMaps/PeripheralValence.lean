import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedMarkings
import WellNestedWordProblem.RelativeSurfaceMaps.CoreValence
import WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-! Reduced peripheral turns give distinct darts. Two passages through
a geometric edge yield two flags at either of its orientations. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

def NoBacktracking (G : PeripheralGraph w) : Prop :=
  ∀ s, G.flagDart (s,false) ≠ G.flagDart (s,true)

private theorem cyclic_adjacent {A : Type} (l : Word A) (reduced : FreeGroup.IsCyclicallyReduced l)
    (k : Fin l.length) :
    opposite (l.get k) ≠ l.get (finRotate l.length k) := by
  have twice : FreeGroup.IsReduced (l ++ l) := by
    simpa [WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.repeated, List.replicate_succ] using
      (reduced.flatten_replicate 2).isReduced
  have cap : k.val + 1 < (l ++ l).length := by simp only [List.length_append]; have := k.isLt; omega
  have pair := List.isChain_iff_getElem.mp twice k.val cap
  rw [List.getElem_append_left k.isLt] at pair
  have successor :
      (l ++ l)[k.val + 1]'cap = l.get (finRotate _ k) := by
    by_cases inside : k.val + 1 < l.length
    · rw [List.getElem_append_left inside]
      exact congrArg l.get (Fin.ext ((WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_val k).trans
        (Nat.mod_eq_of_lt inside)).symm)
    · have last : k.val + 1 = l.length := by have := k.isLt; omega
      rw [List.getElem_append_right (by omega)]
      apply congrArg l.get (Fin.ext ?_)
      change k.val + 1 - l.length = (finRotate l.length k).val
      rw [WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_val, last, Nat.mod_self, Nat.sub_self]
  rw [successor] at pair
  intro eq
  have names := congrArg (fun z : Lit A => z.1) eq
  change (l.get k).1 = (l.get (finRotate _ k)).1 at names
  have signs := pair names
  change (l.get k).2 = (l.get (finRotate _ k)).2 at signs
  have reverse := congrArg (fun z : Lit A => z.2) eq
  change Bool.not (l.get k).2 = (l.get (finRotate _ k)).2 at reverse
  exact (Bool.not_eq_self _).mp (reverse.trans signs.symm)

/-- Cyclical reduction of the target words prevents backtracking in
any graph carrying their marked turns. -/
theorem noBacktracking_of_reduced (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i)) :
    G.NoBacktracking := by
  intro s eq
  have step (t : Tag w) : opposite (cyclicDir w t) ≠ cyclicDir w (cyclicNext w t) := by
    rcases t with ⟨i,k⟩
    exact cyclic_adjacent (w i) (reduced i) k
  apply step ((cyclicNext w).symm (G.phase s))
  have reads := (G.flag_label (s,false)).symm.trans
    ((congrArg G.dartLabel eq).trans (G.flag_label (s,true)))
  simpa only [turnGerm,Equiv.apply_symm_apply] using reads

/-- Recover the directed flag over a given reading of its geometric
edge, reversing the flag across the edge when necessary. -/
theorem flag_over (s : G.Visit) (d : Lit G.E') (read : (G.dart s).1 = d.1) :
    ∃ f : WellNestedWordProblem.GraphPair.Flag G.Visit, G.flagDart f = d ∧
      (if f.2 then f.1 else G.next.symm f.1) = s := by
  rcases signs (x := G.dart s) (y := d) read.symm with eq | eq
  · exact ⟨(s,true),eq.symm,rfl⟩
  · refine ⟨cross G.next (s,true), (G.flag_cross (s,true)).trans eq.symm, ?_⟩
    change G.next.symm (G.next s) = s
    exact G.next.symm_apply_apply s

theorem vertices_visited (read : G.EdgesRead) (connected : (links G.src G.dst).Preconnected)
    (start : G.Visit) (u : G.V) : ∃ s : G.Visit, G.vertex s = u := by
  by_cases atStart : u = G.vertex start
  · exact ⟨start,atStart.symm⟩
  obtain ⟨p,walk⟩ := trace_of_reachable G.src G.dst (connected u (G.vertex start))
  cases walk with
  | nil => exact (atStart rfl).elim
  | cons d _ _ _ =>
    obtain ⟨s,hit⟩ := read d.1
    obtain ⟨f,foot,_⟩ := G.flag_over s d hit
    exact ⟨f.1,(G.flag_origin f).symm.trans (congrArg (initialEnd G.src G.dst) foot)⟩

theorem graph_leafless [Fintype G.V] [Fintype G.E'] (reduced : G.NoBacktracking)
    (visited : ∀ u, ∃ s : G.Visit, G.vertex s = u) (u : G.V) :
    2 ≤ WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.degree G.src G.dst u := by
  obtain ⟨s,at_u⟩ := visited u
  let left : WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.Germ G.src G.dst u :=
    ⟨G.flagDart (s,false),(G.flag_origin (s,false)).trans at_u⟩
  let right : WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.Germ G.src G.dst u :=
    ⟨G.flagDart (s,true),(G.flag_origin (s,true)).trans at_u⟩
  let _ : Nontrivial (WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.Germ G.src G.dst u) :=
    ⟨⟨left,right,fun eq => reduced s (congrArg Subtype.val eq)⟩⟩
  exact Finite.one_lt_card

section

variable [Fintype I]

theorem distinct_endpoints (reduced : G.NoBacktracking) (u : G.V)
    (t : Tag w) (used : t ∈ (G.localPiece u).used) :
    (G.localPiece u).endpoint t used false ≠ (G.localPiece u).endpoint t used true := by
  intro eq
  exact reduced (G.visitOf u t used) (congrArg Subtype.val eq)

private theorem local_flag (u : G.V) (d : G.Darts u) (f : WellNestedWordProblem.GraphPair.Flag G.Visit)
    (at_u : G.vertex f.1 = u) (at_d : G.flagDart f = d.val) :
    ∃ h : (G.phase f.1) ∈ (G.localPiece u).used,
      (G.localPiece u).endpoint (G.phase f.1) h f.2 = d := by
  let h : (G.phase f.1) ∈ (G.localPiece u).used := G.mem_used.mpr ⟨f.1,at_u,rfl⟩
  refine ⟨h,Subtype.ext ?_⟩
  change G.flagDart (G.visitOf u (G.phase f.1) h,f.2) = d.val
  rw [G.visit_eq _ _ _ _ at_u rfl]
  exact at_d

theorem degree_from_two_visits (twice : ∀ e : G.E',
    ∃ s t : G.Visit, s ≠ t ∧ (G.dart s).1 = e ∧ (G.dart t).1 = e)
    (u : G.V) (d : (G.localPiece u).V) :
    ∃ f g : Active (G.localPiece u).used,
      f ≠ g ∧ (G.localPiece u).owner f = d ∧ (G.localPiece u).owner g = d := by
  obtain ⟨s,t,distinct,readS,readT⟩ := twice d.val.1
  obtain ⟨f,fd,fs⟩ := G.flag_over s d.val readS
  obtain ⟨g,gd,gt⟩ := G.flag_over t d.val readT
  have fv : G.vertex f.1 = u :=
    (G.flag_origin f).symm.trans ((congrArg (initialEnd G.src G.dst) fd).trans (G.dart_origin u d))
  have gv : G.vertex g.1 = u :=
    (G.flag_origin g).symm.trans ((congrArg (initialEnd G.src G.dst) gd).trans (G.dart_origin u d))
  obtain ⟨hf,exactF⟩ := G.local_flag u d f fv fd
  obtain ⟨hg,exactG⟩ := G.local_flag u d g gv gd
  refine ⟨⟨(G.phase f.1,f.2),hf⟩,⟨(G.phase g.1,g.2),hg⟩,?_,exactF,exactG⟩
  intro eq
  have samePhase : G.phase f.1 = G.phase g.1 := congrArg (fun h : Active (G.localPiece u).used => h.val.1) eq
  have sameBit : f.2 = g.2 := congrArg (fun h : Active (G.localPiece u).used => h.val.2) eq
  have sameSlot := G.separated (fv.trans gv.symm) samePhase
  have same := congrArg (fun q : WellNestedWordProblem.GraphPair.Flag G.Visit => if q.2 then q.1 else G.next.symm q.1)
    (Prod.ext sameSlot sameBit)
  exact distinct (fs.symm.trans (same.trans gt))

theorem local_uncut (reduced : G.NoBacktracking)
    (twice : ∀ e : G.E', ∃ s t : G.Visit, s ≠ t ∧ (G.dart s).1 = e ∧ (G.dart t).1 = e)
    (deletion : ∀ u, (G.localPiece u).DeletionConnected) (u : G.V) :
    (G.localPiece u).Uncut :=
  ⟨G.distinct_endpoints reduced u,G.degree_from_two_visits twice u,deletion u⟩

end
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.noBacktracking_of_reduced
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.graph_leafless
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.local_uncut
