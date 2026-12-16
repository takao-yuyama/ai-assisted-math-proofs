import WellNestedWordProblem.RelativeSurfaceMaps.BoundaryDegrees
import WNSurfaceGraphBoundarySystem
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.SurfaceGraph.Sewing WellNestedWordProblem.BassSerre WNPlane.FreeFactors MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I P C H U:Type} {X Y:I→Type} [Group H] {t:Rooted U} {a:Action H U t} {A:Pieces a X Y P C}
variable [Fintype I] [Fintype P] (D:Periods A)
namespace Periods
noncomputable def size (i:I):ℕ:=Nat.card (D.Q i)
abbrev Copies:=(i:I)×Fin (copies D.size i)×Fin (repeatSize A.index)
abbrev Rims (i:D.Copies):=Boundary (D.quotient i.1) (A.word i.1)
abbrev Circles:=(i:D.Copies)×D.Rims i
abbrev Raw:=Lifted (Sigma.fst:APort (Y:=Y)→I) D.size (fun j=>Components (D.quotient j.1 (A.PieceWord j)))×Fin (repeatSize A.index)
noncomputable abbrev shuffle:D.Raw≃D.Circles where
  toFun | (⟨⟨i,j⟩,v,s⟩,l)=>⟨⟨i,v,l⟩,j,s⟩
  invFun | ⟨⟨i,v,l⟩,j,s⟩=>(⟨⟨i,j⟩,v,s⟩,l)
  left_inv _:=rfl
  right_inv _:=rfl
noncomputable abbrev tag:=portOf A.port (Sigma.fst:APort (Y:=Y)→I) D.size (fun j=>Components (D.quotient j.1 (A.PieceWord j)))
noncomputable abbrev dir (b:D.Circles):Directions A.index:=direction D.tag A.index (D.shuffle.symm b)
abbrev forget (b:D.Circles):APort (Y:=Y):=⟨b.1.1,b.2.1⟩
noncomputable def tree (i:I):Tree (D.quotient i):=(exists_tree _ (D.onto i)).choose
omit [Fintype I] [Fintype P] in
theorem rooted (i:I):(D.tree i).tree.root=1:=(exists_tree _ (D.onto i)).choose_spec
noncomputable abbrev alphabet (i:D.Copies):=Name (D.quotient i.1) (D.tree i.1)
noncomputable abbrev words (i:D.Copies):=coveredWord (D.quotient i.1) (D.tree i.1) (A.word i.1)
noncomputable abbrev upper (i:D.Copies):=coveredMap (D.quotient i.1) (D.tree i.1) (D.rooted i.1) (A.vertexMap i.1)
noncomputable abbrev leading (b:D.Circles):=A.vertexMap b.1.1 (conjugator (D.quotient b.1.1) (D.tree b.1.1) (A.word b.1.1) b.2)
noncomputable abbrev socket (b:D.Circles):=D.leading b*A.frame (D.forget b) (D.dir b).2
noncomputable abbrev land (b:D.Circles):=A.circle (A.port (D.forget b))
noncomputable abbrev element (c:C):=A.root c^D.K c

theorem socket_read (b:D.Circles):D.upper b.1 (value FreeGroup.of (D.words b.1 b.2))=
    D.socket b*signed (A.sign (D.forget b)) (D.element (D.land b))*(D.socket b)⁻¹:=by
  let e:=D.forget b
  let i:=e.1
  let j:=b.2.1
  let q:=orderOf (D.quotient i (A.PieceWord e))
  let f:=A.frame e (D.dir b).2
  have eq:=orbit_value (D.quotient i) (D.tree i) (D.rooted i) (A.word i j) b.2.2
  have read:=congrArg (A.vertexMap i) eq
  change D.upper b.1 (value FreeGroup.of (D.words b.1 b.2))=A.vertexMap i (conjugator (D.quotient i) (D.tree i) (A.word i) b.2*(A.PieceWord e)^q*(conjugator (D.quotient i) (D.tree i) (A.word i) b.2)⁻¹) at read
  rw [map_mul,map_mul,map_pow,map_inv] at read
  rw [read,A.reads e (D.dir b).2]
  let root:=A.root (D.land b)
  have mc:(f*signed (A.sign e) (root^A.amount e)*f⁻¹)^q=f*signed (A.sign e) (root^(A.amount e*q))*f⁻¹:=by
    change ((MulAut.conj f) (signed _ _))^q=_
    rw [←map_pow]
    cases h:A.sign e <;> simp [h,signed,←pow_mul,inv_pow]
  change D.leading b*(f*signed (A.sign e) (root^A.amount e)*f⁻¹)^q*(D.leading b)⁻¹=_
  rw [mc, Nat.mul_comm (A.amount e) q, D.clock e]
  change D.leading b*(f*signed (A.sign e) (D.element (D.land b))*f⁻¹)*(D.leading b)⁻¹=(D.leading b*f)*signed (A.sign e) (D.element (D.land b))*(D.leading b*f)⁻¹
  group

theorem socket_approach (b:D.Circles):a.act (D.socket b)⁻¹ (A.node b.1.1)=A.point (D.dir b):=by
  change a.act (D.leading b*A.frame (D.forget b) (D.dir b).2)⁻¹ _=_
  rw [mul_inv_rev,act_mul,←map_inv,A.fix]
  exact A.approach _ _

theorem socket_neighbor (b:D.Circles):a.act (D.socket b) (A.center (D.land b))=
    coveredNeighbor (D.quotient b.1.1) (D.tree b.1.1) (A.vertexMap b.1.1) a (A.word b.1.1) (A.neighbor b.1.1) b.2:=by
  change a.act (D.leading b*A.frame (D.forget b) (D.dir b).2) _=_
  rw [act_mul]
  exact congrArg (a.act (D.leading b)) (A.lands (D.forget b) (D.dir b).2)

noncomputable def system:BoundarySystem a D.alphabet D.Rims C where
  w:=D.words
  once i:=covered_once _ _ _ (A.once i.1)
  f:=D.upper
  faithful i:=(A.injective i.1).comp (Subtype.val_injective.comp (basis _ _ (D.rooted i.1)).injective)
  site i:=A.node i.1
  fixed i g:=A.fix i.1 _
  elem:=D.element
  mid:=A.center
  live c:=by simpa [element,isOfFinOrder_pow,(D.positive c).ne'] using A.unbounded c
  stays c:=(Fix a _).pow_mem (A.fixed c) _
  land:=D.land
  frame:=D.socket
  flag b:=A.sign (D.forget b)
  reads:=D.socket_read
  adj b:=by rw [D.socket_approach];exact A.adj _
  stars i j k x hit:=by
    rw [D.socket_neighbor,D.socket_neighbor] at hit
    exact no_fold_cover _ _ (D.rooted i.1) _ _ _ _ (A.stars i.1) j k x hit

#print axioms Periods.system
end Periods
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
