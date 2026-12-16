import SurfaceMCFGChains

/-! Decomposition of an arbitrary finite Eulerian multiset of Cayley arcs,
expressed by testing every additive weight on its closed walks. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cells
open WellNestedWordProblem.SurfaceMCFG.Cayley

inductive Route : Vertex g→List (Arc g)→Vertex g→Prop
  | nil (v) : Route v [] v
  | cons (a : Arc g) : Route (arcEnd a) tail v→Route (arcStart a) (a::tail) v

theorem Route.read {x y : Vertex g} {arcs : List (Arc g)} (r : Route x arcs y) :
    ∃w : Word g,walk x w=arcs ∧ follow x w=y := by
  induction r with
  | nil v => exact ⟨[],rfl,follow_nil v⟩
  | cons a _ ih =>
    obtain ⟨w,h,fw⟩ := ih
    have first := point_back _ a rfl
    have last : advance (arcStart a) (arcLetter a)=arcEnd a := (arc_end ..).symm.trans (congrArg arcEnd first)
    refine ⟨arcLetter a::w,?_,?_⟩
    · rw [walk,first,last,h]
    · change follow (arcStart a) ([arcLetter a]++w)=_
      rw [follow_append,show follow (arcStart a) [arcLetter a]=arcEnd a from last,fw]

noncomputable def flux (v : Vertex g) (a : Arc g) := delta (arcStart a) v-delta (arcEnd a) v

def Balanced (arcs : List (Arc g)) := ∀v,sumZ arcs (flux v)=0

private theorem close_route {g : Nat} (arcs : List (Arc g)) (x y : Vertex g)
    (net : ∀v,sumZ arcs (flux v)=delta x v-delta y v) :
    ∃path rest,Route x path y ∧ Balanced rest ∧
      ∀f : Arc g→Int,sumZ arcs f=sumZ path f+sumZ rest f := by
  classical
  by_cases done_ : x=y
  · subst y
    exact ⟨[],arcs,.nil x,fun v => by rw [net,Int.sub_self],fun f => by simp⟩
  have outgoing : ∃a∈arcs, arcStart a=x := by
    apply Classical.byContradiction
    intro none
    have less (a : Arc g) (ha : a∈arcs) : flux x a≤0 := by
      have different : arcStart a≠x := fun e => none ⟨a,ha,e⟩
      by_cases w : arcEnd a=x <;> simp [flux,delta,different,w] <;> omega
    have bound := sumZ_le arcs less
    rw [sumZ_const,Int.mul_zero,net] at bound
    simp [delta,Ne.symm done_] at bound
  obtain ⟨a,ha,starts⟩ := outgoing
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp ha
  have updated (z : Vertex g) : sumZ (u++v) (flux z)=delta (arcEnd a) z-delta y z := by
    have initial := net z
    rw [eq,sumZ_append,sumZ_cons] at initial
    rw [sumZ_append]
    simp only [flux,starts] at initial ⊢
    omega
  obtain ⟨path,rest,route,closed,weight⟩ := close_route (u++v) (arcEnd a) y updated
  refine ⟨a::path,rest,starts ▸ Route.cons a route,closed,fun f => ?_⟩
  have all := weight f
  rw [sumZ_append] at all
  rw [eq,sumZ_append,sumZ_cons,sumZ_cons]
  omega
termination_by arcs.length
decreasing_by simp [eq]

/-- If every closed walk has nonpositive weight, so does every balanced
multiset. Each recursive step removes at least its first arc. -/
theorem euler_inequality (f : Arc g→Int)
    (closed : ∀ v arcs,Route v arcs v→sumZ arcs f≤0) (arcs : List (Arc g)) (balanced : Balanced arcs) :
    sumZ arcs f≤0 := by
  cases arcs with
  | nil => exact Int.le_refl _
  | cons a es =>
    have net (z : Vertex g) : sumZ es (flux z)=delta (arcEnd a) z-delta (arcStart a) z := by
      have h := balanced z; rw [sumZ_cons] at h
      unfold flux at h ⊢; omega
    obtain ⟨path,rest,route,balance,values⟩ := close_route es (arcEnd a) (arcStart a) net
    have shorter : rest.length<(a::es).length := by
      have sizes := values (fun _ => 1)
      simp only [sumZ_const,Int.mul_one] at sizes
      simp; omega
    have ih := euler_inequality f closed rest balance
    have loop := closed (arcStart a) (a::path) (Route.cons a route)
    have weight := values f
    rw [sumZ_cons] at loop ⊢ ; omega
termination_by arcs.length

end WellNestedWordProblem.SurfaceMCFG.Cells
