import WNGeometryCyclicSubdivision
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The parent-and-height trees used by the splitting have a canonical
connected acyclic simple graph. In particular a nonzero power can fix at
most one vertex if it fixes no edge. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.GroupTree SimpleGraph
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {V G:Type} [GroupLaw G] (D:Rooted V)

def graph : SimpleGraph V where
  Adj:=D.Adj
  symm:=⟨fun _ _=>Or.symm⟩
  loopless:=⟨by
    intro v h
    have s:v≠D.root ∧ D.parent v=v:=h.elim id id
    have e:=D.lower v s.1; rw [s.2] at e; omega⟩

theorem is_tree : (graph D).IsTree := by
  classical
  let X:=graph D
  have up (x:V):X.Reachable x D.root := by
    induction h:D.height x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases base:x=D.root
      · exact base ▸ .rfl
      have lower:=D.lower x base
      have edge:X.Adj x (D.parent x):=Or.inl ⟨base,rfl⟩
      exact edge.reachable.trans (ih _ (by omega) _ rfl)
  have below {x y:V} (adj:X.Adj x y) (le:D.height y≤D.height x):D.parent x=y := by
    rcases adj with ⟨_,e⟩|⟨ne,e⟩
    · exact e
    · have hl:=D.lower y ne; rw [e] at hl; omega
  let _ : Nonempty V:=⟨D.root⟩
  refine ⟨⟨fun x y=>(up x).trans (up y).symm⟩,?_⟩
  intro x p cyc
  obtain ⟨v,hv,great⟩:=Finset.exists_max_image p.support.toFinset D.height ⟨x,List.mem_toFinset.mpr p.start_mem_support⟩
  let q:=p.rotate v (List.mem_toFinset.mp hv)
  have hc:q.IsCycle:=cyc.rotate _
  have largest (y:V) (hy:y∈q.support):D.height y≤D.height v :=
    great _ (List.mem_toFinset.mpr ((p.mem_support_rotate_iff _ _).mp hy))
  have l:=below (q.adj_snd hc.not_nil) (largest _ (q.getVert_mem_support 1))
  have r:=below (q.adj_penultimate hc.not_nil).symm (largest _ (q.getVert_mem_support (q.length-1)))
  exact hc.snd_ne_penultimate (l.symm.trans r)

def translate {D:Rooted V} (A:Action G V D) (g:G) : graph D →g graph D where
  toFun:=A.act g
  map_rel':=A.edge g

theorem distance_invariant {D:Rooted V} (A:Action G V D) (g:G) (x y:V) :
    (graph D).dist (A.act g x) (A.act g y)=(graph D).dist x y := by
  let X:=graph D
  have le (h:G) (u v:V) : X.dist (A.act h u) (A.act h v)≤X.dist u v := by
    obtain ⟨p,_,hp⟩:=(is_tree D).connected.exists_path_of_dist u v
    exact (X.dist_le (p.map (translate A h))).trans (by simpa using hp.le)
  apply Nat.le_antisymm (le g x y)
  have ret (v:V):A.act g⁻¹ (A.act g v)=v:=by rw [←A.mul]; change A.act (g⁻¹*g) v=v; rw [inv_mul_cancel]; exact A.unit v
  simpa only [ret] using le g⁻¹ (A.act g x) (A.act g y)

theorem fixed_edge_of_two {D:Rooted V} (A:Action G V D) (g:G) {x y:V}
    (ne:x≠y) (first:A.act g x=x) (last:A.act g y=y) :
    ∃v,D.Adj x v ∧ A.act g v=v := by
  let X:=graph D
  obtain ⟨p,_,hlen⟩:=(is_tree D).connected.exists_path_of_dist x y
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ w _ edge rest =>
    have one:X.dist w y+1=X.dist x y := by
      have alt:=(is_tree D).dist_eq_dist_add_one_of_adj y edge
      have bound:=X.dist_le rest
      rw [Walk.length_cons] at hlen
      rw [(X.dist_comm (u:=y) (v:=x)),(X.dist_comm (u:=y) (v:=w))] at alt; dsimp [X] at *; omega
    have edge':X.Adj x (A.act g w):=first ▸ A.edge g edge
    have len':X.dist (A.act g w) y+1=X.dist x y:=by rw [←last,distance_invariant, last,one]
    obtain ⟨s,_,hs⟩:=(is_tree D).connected.exists_path_of_dist (A.act g w) y
    have pp:(rest.cons edge).IsPath:=(rest.cons edge).isPath_of_length_eq_dist hlen
    have qq:(s.cons edge').IsPath:=(s.cons edge').isPath_of_length_eq_dist (by rw [Walk.length_cons,hs]; exact len')
    have eq:=((is_tree D).isAcyclic.subsingleton_path x y).elim ⟨s.cons edge',qq⟩ ⟨rest.cons edge,pp⟩
    exact ⟨w,edge,by simpa using congrArg (fun z:X.Path x y=>z.val.snd) eq⟩

#print axioms fixed_edge_of_two
end WellNestedWordProblem.Geometry.TreeSplitting
