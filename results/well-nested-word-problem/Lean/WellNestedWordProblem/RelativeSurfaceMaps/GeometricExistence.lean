import WellNestedWordProblem.RelativeSurfaceMaps.CoveredBoundaryMass
import WellNestedWordProblem.RelativeSurfaceMaps.MarkedSurfaceSewing
import WellNestedWordProblem.RelativeSurfaceMaps.NoClosedInFree
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.Rotation WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam
attribute [local instance] WNPlane.projectInstance
variable {I P C H U:Type} {X Y:I→Type} [Group H] {t:Rooted U} {a:Action H U t} (A:Pieces a X Y P C)
variable [Fintype I] [Fintype P] [Fintype C] [∀i,Fintype (X i)] [∀i,Fintype (Y i)] [∀i,Nonempty (Y i)]

/-- From an actual relative tree of finite surface pieces, construct
an essential quadratic family for the prescribed marked cylinders.
The normalization includes every cyclic edge index and every sheet
of a local piece. -/
theorem geometric_family {E:Type} [Fintype E] [DecidableEq E] (basis:H≃*FreeGroup E) (marked:C→Prop)
    (onto:Function.Surjective A.circle) (many:∀c,¬marked c→Nontrivial (Fiber (whereAt A.circle A.index) c))
    (n:ℕ) (pos:0<n) (mass:∀p,total A.port A.deg p=n):
    ∃F:QuadraticFamily (fun c:Mark marked=>A.root c.val),∃s:ℕ,0<s ∧ F.sheets=s*n ∧ F.defect=(s:ℤ)*(∑i,((Nat.card (X i):ℤ)-1)):=by
  classical
  obtain ⟨D⟩:=synchronized A basis
  let B:=D.system
  let cSite:=whereAt A.circle A.index
  have all:Function.Surjective cSite:=by
    intro c;obtain ⟨p,hp⟩:=onto c
    exact ⟨⟨p,⟨0,A.ipos p⟩⟩,hp⟩
  let p:=(fun c:Mark marked=>A.root c.val)
  let w:=(fun c:Mark marked=>D.K c.val)
  let _ (i:D.Copies):Fintype (D.alphabet i):=Fintype.ofFinite _
  let _ (i:D.Copies):Fintype (D.Rims i):=Fintype.ofFinite _
  let _ (i:D.Copies):Nonempty (D.Rims i):=⟨⟨Classical.choice inferInstance,Quotient.mk'' 1⟩⟩
  have same (x:D.Circles):B.land x=cSite (D.dir x):=rfl
  have equal (x y:Directions A.index) (eq:cSite x=cSite y):Nat.card (Fiber D.dir x)=Nat.card (Fiber D.dir y):=D.equal_mass n mass eq
  have apart (i j:D.Circles) (eq:B.land i=B.land j) (ne:D.dir i≠D.dir j):B.approach i≠B.approach j:=by
    change a.act (D.socket i)⁻¹ (A.node i.1.1)≠a.act (D.socket j)⁻¹ (A.node j.1.1)
    rw [D.socket_approach,D.socket_approach]
    exact A.different _ _ eq ne
  have uniform (c:Mark marked):Nat.card (Fiber D.dir (anchor cSite all c.val))*w c=D.scale*n:=by
    let u:=anchor cSite all c.val
    have eq:A.circle u.1=c.val:=site_anchor cSite all c.val
    simpa only [eq,w] using D.raw_mass n mass u
  let _ : IsFreeGroup H:=IsFreeGroup.ofMulEquiv basis.symm
  let _ : Group.FG H:=Group.fg_of_surjective (f:=basis.symm.toMonoidHom) basis.symm.surjective
  obtain ⟨F,sh,defect⟩:=Weighted.marked_sewing B cSite all marked D.dir same equal many apart p w
    (fun c=>D.positive c.val) (fun c=>A.fixed c.val) (fun _=>rfl) (D.scale*n) (Nat.mul_pos D.scale_pos pos) uniform (Polygon.Open.excludes_free H)
  refine ⟨F,2*D.scale,Nat.mul_pos (by decide) D.scale_pos,by rw [sh,Nat.mul_assoc],?_⟩
  rw [defect,D.euler];push_cast;ring

#print axioms geometric_family
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
