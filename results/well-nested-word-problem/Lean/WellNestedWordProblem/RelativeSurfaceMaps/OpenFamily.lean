import WellNestedWordProblem.RelativeSurfaceMaps.OpenComponent
import WellNestedWordProblem.RelativeSurfaceMaps.OpenClosure
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticCoverRank
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Relative
variable {I E K C H U L:Type} {X J:I→Type} [Group H] {t:MullerSchupp.GroupTree.Rooted U}
attribute [local instance] WNPlane.projectInstance
variable {a:MullerSchupp.GroupTree.Action H U t} (B:BoundarySystem a X J C) (p:(E×Bool)⊕K≃(i:I)×J i)
variable (S:Welding B p)

noncomputable def allMarks:((c:Component p)×Marks p c)≃K:=Equiv.sigmaFiberEquiv (fun k=>(seamGraph (wired p)).connectedComponentMk (openPort p k).1)
noncomputable def allVertices:((c:Component p)×c)≃I:=Equiv.sigmaFiberEquiv (seamGraph (wired p)).connectedComponentMk

include S in
theorem assemble [Fintype I] [Fintype E] [Fintype K] [∀i,Fintype (X i)] [∀i,Nonempty (J i)]
    (mark:L→C) (port:K→L) (place:∀k,B.land (openPort p k)=mark (port k))
    (target:L→H) (depth:L→ℕ) (positive:∀j,0<depth j)
    (fixed:∀j,a.act (target j) (B.mid (mark j))=B.mid (mark j)) (units:∀j,B.elem (mark j)=(target j)^depth j)
    (n:ℕ) (pos:0<n) (mass:∀j,total port (depth∘port) j=n) (none:Polygon.Open.Excludes H):
    ∃F:QuadraticFamily target,F.sheets=n ∧ F.defect=∑i,((Nat.card (X i):ℤ)-1):=by
  classical
  let _:Fintype (Component p):=Fintype.ofFinite _
  let (c:Component p):Fintype (Marks p c):=Fintype.ofFinite _
  let (c:Component p):Fintype c:=Fintype.ofFinite _
  have chooseChart (c:Component p):∃q:QuadraticChart target (Marks p c),
      (Nat.card q.X:ℤ)-1=∑i:c,((Nat.card (X i.val):ℤ)-1) ∧
       q.map.port=port∘Subtype.val ∧ q.map.degree=depth∘port∘Subtype.val:=by
    let _ :Fintype (Edges p c):=Fintype.ofFinite _
    let _ :Nonempty (Marks p c):=component_has_mark B p S none c
    let v:c:=Classical.choice c.nonempty_supp.coe_sort
    obtain ⟨T⟩:=local_tree p c v
    let ls:List (Edges p c):=Finset.univ.toList
    have loc (k:Marks p c):(B.restrict c.supp).land (openPort (partition p c) k)=mark (port k.val):=place k.val
    exact component_chart (B.restrict c.supp) (partition p c) T (S.restrict B p c) ls (by simp [ls])
      mark _ loc target depth positive fixed units none (Finset.nodup_toList _)
  choose q euler ports deg using chooseChart
  let G:QuadraticFamily target:={
    V:=Component p,J:=Marks p,piece:=q,sheets:=n,positive:=pos,
    uniform:=by
      intro j
      let f (s:(c:Component p)×Marks p c):=(q s.1).map.port s.2
      let d (s:(c:Component p)×Marks p c):=(q s.1).map.degree s.2
      let e:=allMarks p
      have name (s):f s=port (e s):=congrFun (ports s.1) s.2
      have weight (s):d s=(depth∘port) (e s):=congrFun (deg s.1) s.2
      let eq:=restrictEquiv e f port (fun s=>(name s).symm) j
      change total f d j=n
      rw [←mass j,sum_over,sum_over]
      exact Fintype.sum_equiv eq _ _ (fun x=>weight x.val)}
  refine ⟨G,rfl,?_⟩
  change (∑c:Component p,((Nat.card (q c).X:ℤ)-1))=_
  simp only [euler]
  calc _=∑z:(c:Component p)×c,((Nat.card (X z.2.val):ℤ)-1):=(Fintype.sum_sigma _).symm
       _=_:=Fintype.sum_equiv (allVertices p) _ _ (fun _=>rfl)
#print axioms assemble
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
