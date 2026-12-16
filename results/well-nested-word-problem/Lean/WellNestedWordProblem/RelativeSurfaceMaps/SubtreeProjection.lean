import WNGeometryRootedPaths
import WNPlaneRootedTreeAction
import WNBassCyclicAttachments

namespace WellNestedWordProblem.RelativeSurfaceMaps.SubtreeProjection
open MullerSchupp.GroupTree SimpleGraph WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {V G:Type} [Group G]

private def ancestor (t:Rooted V) (m:ℕ) (v:V):V:=
  if h:m<t.height v then ancestor t m (t.parent v) else v
termination_by t.height v
decreasing_by
  have away:v≠t.root:=by intro eq;rw [eq,t.root_zero] at h;omega
  have low:=t.lower v away;omega

private theorem adjacent_ancestors (t:Rooted V) {m:ℕ} {x y:V} (ex:m≤t.height x) (ey:m≤t.height y) (edge:t.Adj x y):
    ancestor t m x=ancestor t m y:=by
  have step (u v:V) (hv:m≤t.height v) (away:u≠t.root) (par:t.parent u=v):ancestor t m u=ancestor t m v:=by
    have low:=t.lower u away
    rw [par] at low
    rw [ancestor,dif_pos (show m<t.height u by omega),par]
  rcases edge with ⟨away,par⟩|⟨away,par⟩
  · exact step x y ey away par
  · exact (step y x ex away par).symm

private theorem const_walk {U D:Type} {X:SimpleGraph U} (f:U→D) (eq:∀{u v},X.Adj u v→f u=f v)
    {u v:U} (p:X.Walk u v):f u=f v:=by
  induction p with
  | nil=>rfl
  | cons e _ ih=>exact (eq e).trans ih

/-- Every nonempty connected vertex subset in a simplicial tree has
a unique point nearest a given vertex, without local finiteness. -/
theorem nearest {X:SimpleGraph V} (tree:X.IsTree) (base:V) (S:Set V) (yes:S.Nonempty)
    (conn:(X.induce S).Preconnected):∃!u:S,∀v:S,X.dist base u.val≤X.dist base v.val:=by
  classical
  let t:=WNPlane.TreeAction.rooted tree base
  obtain ⟨m,⟨u,mu⟩,min⟩:=Nat.findX (p:=fun m=>∃u:S,t.height u.val=m) ⟨_,⟨yes.choose,yes.choose_spec⟩,rfl⟩
  have lower (v:S):m≤t.height v.val:=by by_contra! less;exact min _ less ⟨v,rfl⟩
  refine ⟨u,fun v=>show t.height u.val≤t.height v.val by rw [mu];exact lower v,?_⟩
  intro v small
  have same:t.height v.val=m:=le_antisymm ((small u).trans_eq mu) (lower v)
  let f (x:S):=ancestor t m x.val
  have transport {x y:S} (edge:(X.induce S).Adj x y):f x=f y:=
    adjacent_ancestors t (lower x) (lower y) ((WNPlane.TreeAction.adjacency tree base _ _).mpr edge)
  have value (y:S) (eq:t.height y.val=m):f y=y.val:=by
    change ancestor t m y.val=y.val
    rw [ancestor,dif_neg (by omega)]
  obtain ⟨path⟩:=conn v u
  exact Subtype.ext ((value v same).symm.trans ((const_walk f transport path).trans (value u mu)))

/-- If a subgroup fixes a vertex anywhere, then it fixes a vertex in
every invariant nonempty connected subtree. In particular, blowing up
a vertex by a relative action with no global fixed point makes its old
stabilizer nonelliptic in the full refinement. -/
theorem fixed_in_subtree {t:Rooted V} (a:Action G V t) (H:Subgroup G) (S:Set V) (yes:S.Nonempty)
    (conn:((WellNestedWordProblem.Geometry.TreeSplitting.graph t).induce S).Preconnected)
    (stable:∀g∈H,∀v∈S,a.act g v∈S) (base:V) (fixed:H≤Fix a base):
    ∃v∈S,H≤Fix a v:=by
  let X:=WellNestedWordProblem.Geometry.TreeSplitting.graph t
  obtain ⟨u,dist,unique⟩:=nearest (WellNestedWordProblem.Geometry.TreeSplitting.is_tree t) base S yes conn
  refine ⟨u.val,u.property,fun g hg=>?_⟩
  let v:S:=⟨a.act g u.val,stable g hg _ u.property⟩
  have length:X.dist base v.val=X.dist base u.val:=by
    have h:=WellNestedWordProblem.Geometry.TreeSplitting.distance_invariant a g base u.val
    rw [show a.act g base=base from fixed hg] at h
    exact h
  exact congrArg Subtype.val (unique v (fun w=>length.trans_le (dist w)))

#print axioms nearest
#print axioms fixed_in_subtree
end WellNestedWordProblem.RelativeSurfaceMaps.SubtreeProjection
