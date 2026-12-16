import WNBassCyclicProjection
import WNGeometryRootedPaths
import WNSurfaceGraphTreeGauges

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

def domainGraph:SimpleGraph (Orbit a):=(WellNestedWordProblem.Geometry.TreeSplitting.graph t).comap d.point

theorem domain_tree:(domainGraph d).IsTree:=by
  let root:=orbitOf a t.root
  let _ : Nonempty (Orbit a):=⟨root⟩
  have reaches (x:Orbit a):(domainGraph d).Reachable x root:=by
    induction h:d.level x using Nat.strong_induction_on generalizing x with
    | h n ih=>
      by_cases eq:x=root
      · exact eq ▸ .rfl
      obtain ⟨p,low,adj⟩:=d.link x eq
      exact (show (domainGraph d).Adj p x from adj).symm.reachable.trans (ih _ (low.trans_eq h) p rfl)
  have inj:Function.Injective d.point:=fun x y eq=>(d.class_point x).symm.trans ((congrArg (orbitOf a) eq).trans (d.class_point y))
  exact ⟨⟨fun x y=>(reaches x).trans (reaches y).symm⟩,
    (WellNestedWordProblem.Geometry.TreeSplitting.is_tree t).isAcyclic.comap (SimpleGraph.Hom.comap d.point _) inj⟩

theorem same_orbit_ends (e b:Edge t) (eq:orbitEdge a e=orbitEdge a b):
    (orbitOf a e.src=orbitOf a b.src ∧ orbitOf a e.dst=orbitOf a b.dst) ∨
    (orbitOf a e.src=orbitOf a b.dst ∧ orbitOf a e.dst=orbitOf a b.src):=by
  obtain ⟨g,rfl|rfl⟩:=Quotient.exact eq
  · exact Or.inl ⟨(orbit_act a g e.src).symm,(orbit_act a g e.dst).symm⟩
  · exact Or.inr ⟨(orbit_act a g e.src).symm,(orbit_act a g e.dst).symm⟩

/-- The internal geometric edge classes of the chosen Bass--Serre
domain form precisely the spanning tree of its quotient graph. -/
theorem internal_spanning:
    ∃T:Choice (fun q=>orbitOf a (representative d q).src) (fun q=>orbitOf a (representative d q).dst),
      T.tree.root=orbitOf a t.root ∧ ∀q,inTree T q ↔ Internal d q:=by
  let r:=TreeAction.rooted (domain_tree d) (orbitOf a t.root)
  let edge (x:Orbit a) (h:x≠r.root):Edge t:=⟨d.point (r.parent x),d.point x,(TreeAction.parent_spec (domain_tree d) (orbitOf a t.root) x h).1.symm⟩
  let bond (x:Orbit a) (h:x≠r.root):=orbitEdge a (edge x h)
  have join (x:Orbit a) (h:x≠r.root):
      (orbitOf a (representative d (bond x h)).src=r.parent x ∧ orbitOf a (representative d (bond x h)).dst=x) ∨
      (orbitOf a (representative d (bond x h)).src=x ∧ orbitOf a (representative d (bond x h)).dst=r.parent x):=by
    simpa only [edge,d.class_point] using same_orbit_ends (a:=a) (representative d (bond x h)) (edge x h) (represents d _)
  let T:Choice (fun q=>orbitOf a (representative d q).src) (fun q=>orbitOf a (representative d q).dst):=⟨r,bond,join⟩
  refine ⟨T,rfl,fun q=>⟨?_,?_⟩⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨edge x h,rfl,home_point d _,home_point d _⟩
  · intro int_
    let e:=representative d q
    let x:=orbitOf a e.src
    let y:=orbitOf a e.dst
    obtain ⟨l,k⟩:=in_domain d int_
    have left:d.point x=e.src:=l
    have right:d.point y=e.dst:=k
    have adj:(domainGraph d).Adj x y:=by change t.Adj (d.point x) (d.point y);rw [left,right];exact e.edge
    rcases (TreeAction.adjacency (domain_tree d) (orbitOf a t.root) x y).mpr adj with ⟨h,p⟩|⟨h,p⟩
    · refine ⟨x,h,?_⟩
      have eq:edge x h=e.rev:=Edge.ext ((congrArg d.point p).trans right) left
      exact (congrArg (orbitEdge a) eq).trans ((orbitEdge_rev (a:=a) e).trans (represents d q))
    · refine ⟨y,h,?_⟩
      have eq:edge y h=e:=Edge.ext ((congrArg d.point p).trans left) right
      exact (congrArg (orbitEdge a) eq).trans (represents d q)

#print axioms domain_tree
#print axioms internal_spanning
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
