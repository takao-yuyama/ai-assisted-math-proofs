import WellNestedWordProblem.RelativeSurfaceMaps.PartialDevelopment
import WellNestedWordProblem.RelativeSurfaceMaps.PartialComponents
import WellNestedWordProblem.RelativeSurfaceMaps.OpenQuadraticBasis
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {I E K C H U:Type} {X J:I→Type} [Group H] {t:MullerSchupp.GroupTree.Rooted U}
attribute [local instance] WNPlane.projectInstance
variable {a:MullerSchupp.GroupTree.Action H U t} (B:BoundarySystem a X J C) (p:(E×Bool)⊕K≃(i:I)×J i)
variable (S:Welding B p)
include S

theorem must_open [Finite I] [Fintype E] [∀i,Finite (X i)] [Nonempty I] [∀i,Nonempty (J i)]
    (T:Choice (source (wired p)) (target (wired p))) (none:Polygon.Open.Excludes H):Nonempty K:=by
  classical
  by_contra empty
  let _:IsEmpty K:=not_nonempty_iff.mp empty
  let pair:E×Bool≃(i:I)×J i:=(Equiv.sumEmpty _ K).symm.trans p
  let i:I:=Classical.choice inferInstance
  let e: E:=(pair.symm ⟨i,Classical.choice inferInstance⟩).1
  obtain ⟨g,pos,f,inj⟩:=B.sew_tree pair T e S.same S.flags S.distinct
  exact none g pos f inj

theorem Welding.restrict (c:Component p):Welding (B.restrict c.supp) (partition p c):=by
  constructor
  · intro e;exact S.same e.val
  · intro e b;cases b <;> exact S.flags e.val _
  · intro e;exact S.distinct e.val

theorem component_has_mark [Finite I] [Finite E] [∀i,Finite (X i)] [∀i,Nonempty (J i)]
    (none:Polygon.Open.Excludes H) (c:Component p):Nonempty (Marks p c):=by
  classical
  let _ :Fintype (Edges p c):=Fintype.ofFinite _
  let _:Nonempty c:=c.nonempty_supp.coe_sort
  let v:c:=Classical.choice inferInstance
  obtain ⟨T⟩:=local_tree p c v
  exact must_open (B.restrict c.supp) (partition p c) (S.restrict B p c) T none

#print axioms component_has_mark
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
