import TreeFreeGroup
import WNFreeIndex
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Turn an actual connected acyclic simple graph, together with an
action by automorphisms, into the rooted tree used by the project's
finite-stabilizer theorem. -/
namespace WNPlane.TreeAction
open SimpleGraph
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {X:SimpleGraph V}

theorem down (tree:X.IsTree) (o v:V) (ne:v≠o) : ∃w,X.Adj v w ∧ X.dist o w+1=X.dist o v := by
  obtain ⟨p,_,len⟩ := tree.connected.exists_path_of_dist v o
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ w _ edge rest =>
    have bound := X.dist_le rest
    have alt := tree.dist_eq_dist_add_one_of_adj o edge
    rw [(X.dist_comm (u:=w) (v:=o))] at bound
    rw [(X.dist_comm (u:=v) (v:=o)),SimpleGraph.Walk.length_cons] at len
    exact ⟨w,edge,by omega⟩

theorem down_unique (tree:X.IsTree) (o v x y:V) (ex:X.Adj v x) (ey:X.Adj v y)
    (hx:X.dist o x+1=X.dist o v) (hy:X.dist o y+1=X.dist o v) : x=y := by
  obtain ⟨p,_,hp⟩ := tree.connected.exists_path_of_dist x o
  obtain ⟨q,_,hq⟩ := tree.connected.exists_path_of_dist y o
  have lenX : (p.cons ex).length=X.dist v o := by rw [Walk.length_cons,hp,(X.dist_comm (u:=x) (v:=o)),hx,X.dist_comm]
  have lenY : (q.cons ey).length=X.dist v o := by rw [Walk.length_cons,hq,(X.dist_comm (u:=y) (v:=o)),hy,X.dist_comm]
  have eq := (tree.isAcyclic.subsingleton_path v o).elim ⟨p.cons ex,(p.cons ex).isPath_of_length_eq_dist lenX⟩
    ⟨q.cons ey,(q.cons ey).isPath_of_length_eq_dist lenY⟩
  have e := congrArg (fun z:X.Path v o => z.val.snd) eq
  exact ((Walk.snd_cons p ex).symm.trans e).trans (Walk.snd_cons q ey)

noncomputable def parent (tree:X.IsTree) (o v:V) : V := by
  classical
  exact if h:v=o then o else (down tree o v h).choose

theorem parent_spec (tree:X.IsTree) (o v:V) (ne:v≠o) :
    X.Adj v (parent tree o v) ∧ X.dist o (parent tree o v)+1=X.dist o v := by
  classical
  simp only [parent,dite_eq_right ne]; exact (down tree o v ne).choose_spec

noncomputable def rooted (tree:X.IsTree) (o:V) : MullerSchupp.GroupTree.Rooted V where
  root := o
  height v := X.dist o v
  parent := parent tree o
  root_zero := X.dist_self
  zero_root v e := ((tree.connected o v).dist_eq_zero_iff.mp e).symm
  lower v h := (parent_spec tree o v h).2

theorem adjacency (tree:X.IsTree) (o v w:V) : (rooted tree o).Adj v w ↔ X.Adj v w := by
  constructor
  · rintro (⟨ne,rfl⟩|⟨ne,rfl⟩)
    · exact (parent_spec tree o v ne).1
    · exact (parent_spec tree o w ne).1.symm
  · intro e
    have descend {v w:V} (e:X.Adj v w) (dist:X.dist o v=X.dist o w+1) : v≠o ∧ parent tree o v=w := by
      have ne : v≠o := by intro eq; rw [eq,X.dist_self] at dist; omega
      have h := parent_spec tree o v ne
      exact ⟨ne,down_unique tree o v _ w h.1 e h.2 dist.symm⟩
    rcases tree.dist_eq_dist_add_one_of_adj o e with lt|gt
    · exact Or.inl (descend e lt)
    · exact Or.inr (descend e.symm gt)

variable [MulAction G V]

def Preserves (G:Type) [Group G] {V:Type} [MulAction G V] (X:SimpleGraph V) :=
  ∀(g:G) {v w:V},X.Adj v w→X.Adj (g•v) (g•w)

noncomputable def action (tree:X.IsTree) (o:V) (pres:Preserves G X) : MullerSchupp.GroupTree.Action G V (rooted tree o) where
  act g x := g•x
  unit x := one_smul G x
  mul g h x := mul_smul g h x
  edge g {v w} e := (adjacency tree o _ _).mpr (pres g ((adjacency tree o v w).mp e))

theorem no_inversions (tree:X.IsTree) (o:V) (pres:Preserves G X)
    (faith:∀(g:G) (v w:V),X.Adj v w→ g•v=w→ g•w≠v)
    (verts:∃v:List V,∀x,∃y∈v,∃g:G,g•y=x)
    (stab:∀v:V,{g:G | g•v=v}.Finite) :
    ∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  classical
  apply (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp
  refine MullerSchupp.GroupTree.isVirtuallyFree_of_tree (a:=action tree o pres) ?_ verts ?_
  · intro g v w e; exact faith g v w ((adjacency tree o v w).mp e)
  · intro v
    exact ⟨(stab v).toFinset.toList,fun g h => Finset.mem_toList.mpr ((stab v).mem_toFinset.mpr h)⟩

#print axioms no_inversions
end WNPlane.TreeAction
