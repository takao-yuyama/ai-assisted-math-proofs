import WNGeometryCommensuratedEdge
import WNGeometryCutVertexGroups

/-! The splitting obtained from one rich orbit of nested boundary cuts
really has one unoriented edge orbit before barycentric subdivision. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupTree WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.Geometry.RayBoundary MullerSchupp.NestedWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {f:G→Bool} {h:G}
variable {raw:∀g u:G,Compatible {x:G | f (g*x)=true} {x:G | f (u*x)=true}}

private theorem both_ends {X W:Type} (S:System X W) {w:W} {p q x y:Vertex S}
    (one:FlipsAt S p q w) (two:FlipsAt S x y w) :
    (p=x ∧ q=y) ∨ (p=y ∧ q=x) := by
  have rev:FlipsAt S q p w:=⟨one.1.symm,fun u ne=>(one.2 u ne).symm⟩
  rcases edge_unique S one two with ux|uy <;> rcases edge_unique S rev two with vx|vy
  · exact (one.1 (by rw [ux,vx])).elim
  · exact Or.inl ⟨ux,vy⟩
  · exact Or.inr ⟨uy,vx⟩
  · exact (one.1 (by rw [uy,vy])).elim

theorem cut_edge_orbit (I:Invariant (system f raw)) (m:MullerSchupp.CenterGeometry.Marking ev)
    (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
    (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite)
    (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ f g=b) :
    let S:=system f raw
    let A:=action I
    ∃x y:Vertex S,(tree S).Adj x y ∧ OneEdge A x y ∧
      h∈(fixes A x ⊓ fixes A y:Subgroup G) ∧
      ∀t∈(fixes A x ⊓ fixes A y:Subgroup G),∃n:Nat,0<n ∧ t^n∈Subgroup.zpowers h := by
  classical
  let S:=system f raw
  let A:=action I
  have non:∃x:Vertex S,x≠origin S:=by
    by_contra! trivial
    exact no_fixed_vertex I m stable small rich ⟨origin S,fun g=>trivial (move I g (origin S))⟩
  obtain ⟨p,np⟩:=non
  have adj:(tree S).Adj p (parent S p):=Or.inl ⟨np,rfl⟩
  obtain ⟨⟨_,g,rfl⟩,edge⟩:=(flip_iff S _ _).mpr adj
  let x:=move I g p; let y:=move I g (parent S p)
  have base:FlipsAt S x y (atWall f 1):=by
    have tr:=moved_flip I g edge
    change FlipsAt S x y (pull I g⁻¹ (atWall f g)) at tr
    simpa only [pull_at,mul_inv_cancel] using tr
  have exy:(tree S).Adj x y:=(flip_iff S _ _).mp ⟨_,base⟩
  have single:OneEdge A x y:=by
    intro u v ad
    obtain ⟨⟨_,t,rfl⟩,cur⟩:=(flip_iff S u v).mpr ad
    have tr:=moved_flip I t⁻¹ base
    change FlipsAt S (move I t⁻¹ x) (move I t⁻¹ y) (pull I (t⁻¹)⁻¹ (atWall f 1)) at tr
    rw [inv_inv,pull_at,one_mul] at tr
    exact ⟨t⁻¹,both_ends S cur tr⟩
  let H:=stabilizer I (atWall f 1)
  obtain ⟨z,shape,index⟩:=cyclic_stabilizer I m stable small rich (1:G)
  have zh:z.val=h:=by simpa using shape
  have hh:h∈H:=zh ▸ z.property
  have sameAt:(move I h x).ori (atWall f 1)=x.ori (atWall f 1) := by
    change (x.ori (pull I h (atWall f 1)) ^^ (f (1*h) ^^ f 1))=_
    have value:f h=f 1:=by simpa using stable 1 1
    rw [show pull I h (atWall f 1)=atWall f 1 from hh,one_mul,value,Bool.xor_self,Bool.xor_false]
  have fixesBoth:h∈(fixes A x ⊓ fixes A y:Subgroup G):=by
    rcases (edge_stabilizer I base h).mp hh with direct|reverse
    · exact direct
    · exact (base.1 (by rw [reverse.1] at sameAt; exact sameAt.symm)).elim
  refine ⟨x,y,exy,single,fixesBoth,?_⟩
  intro t ht
  have tH:t∈H:=(edge_stabilizer I base t).mpr (Or.inl ht)
  let element:H:=⟨t,tH⟩
  obtain ⟨n,pn,_,k,eq⟩:=(Subgroup.zpowers z).exists_pow_mem_of_index_ne_zero index.index_ne_zero element
  refine ⟨n,pn,k,?_⟩
  have e:=congrArg Subtype.val eq
  change z.val^k=t^n at e; simpa only [zh] using e

#print axioms cut_edge_orbit
end WellNestedWordProblem.Geometry.CyclicWallTree
