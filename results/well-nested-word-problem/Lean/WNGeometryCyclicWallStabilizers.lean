import WNGeometryCyclicWallAction
import Mathlib.GroupTheory.Index

namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.RayBoundary Set MullerSchupp.NestedWallTree
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {f:G→Bool} {h:G}
variable {raw:∀g u:G,Compatible {x:G | f (g*x)=true} {x:G | f (u*x)=true}}
variable (I:Invariant (system f raw)) (m:MullerSchupp.CenterGeometry.Marking ev)
variable (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
variable (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite)
variable (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ f g=b)

def stabilizer (w:Wall f) : Subgroup G where
  carrier := {g | pull I g w=w}
  one_mem' := pull_one I _
  mul_mem' := by intro x y hx hy; exact (pull_mul I x y w).trans ((congrArg (pull I y) hx).trans hy)
  inv_mem' := by intro x hx; change pull I x⁻¹ w=w; exact (congrArg (pull I x⁻¹) hx).symm.trans (pull_restore I x w)

private theorem conj_power (a h:G) (k:Int) : (a⁻¹*h*a)^k=a⁻¹*h^k*a := by
  simpa only [MulAut.conj_apply,inv_inv] using (map_zpow (MulAut.conj a⁻¹) h k).symm

include stable small rich in
theorem cyclic_stabilizer (a:G) : ∃z:stabilizer I (atWall f a),
    z.val=a⁻¹*h*a ∧ (Subgroup.zpowers z).FiniteIndex := by
  classical
  let w:=atWall f a
  let H:=stabilizer I w
  have inH:a⁻¹*h*a∈H := by
    change pull I (a⁻¹*h*a) (atWall f a)=atWall f a
    rw [pull_at]; simp only [←mul_assoc,mul_inv_cancel,one_mul]
    apply label_coset stable; apply (Schreier.same_coset h _ _).mpr
    exact ⟨-1,by simp⟩
  let z:H:=⟨a⁻¹*h*a,inH⟩
  refine ⟨z,rfl,Subgroup.finiteIndex_iff_finite_quotient.mpr ?_⟩
  let coord (x:H) := Schreier.vertex h (a*x.val⁻¹)
  let U:=Set.range coord
  have limited:U.Finite := by
    apply (finite_fiber m small rich w).subset
    rintro v ⟨x,rfl⟩
    change atWall f (Schreier.normal m h (coord x))=w
    have eq:atWall f (Schreier.normal m h (coord x))=atWall f (a*x.val⁻¹) := label_coset stable (Schreier.normal_coset m h _)
    have keep:pull I x.val⁻¹ (atWall f a)=w := H.inv_mem x.property
    rwa [eq,←pull_at I] 
  let _ : Finite U := limited.to_subtype
  let repr (v:U) : H := Classical.choose v.property
  have spec (v:U) : coord (repr v)=v.val := Classical.choose_spec v.property
  apply Finite.of_surjective (fun v:U=>(repr v:H ⧸ Subgroup.zpowers z))
  intro t; induction t using QuotientGroup.induction_on with
  | H x =>
    let v:U:=⟨coord x,⟨x,rfl⟩⟩
    refine ⟨v,Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)⟩
    have eq:coord (repr v)=coord x := spec v
    obtain ⟨k,rel⟩ := (Schreier.same_coset h _ _).mp eq
    have xval:x.val=((repr v).val*a⁻¹)*(h^k)⁻¹*a := by
      calc x.val = (a*x.val⁻¹)⁻¹*a := by group
           _ = _ := by rw [rel]; group
    apply Subgroup.mem_zpowers_iff.mpr; refine ⟨-k,Subtype.ext ?_⟩
    change (a⁻¹*h*a)^(-k)=(repr v).val⁻¹*x.val
    rw [conj_power,zpow_neg,xval]; group

theorem edge_stabilizer {u v:Vertex (system f raw)} {w:Wall f}
    (edge:FlipsAt (system f raw) u v w) (g:G) :
    g∈stabilizer I w ↔
      (move I g u=u ∧ move I g v=v) ∨ (move I g u=v ∧ move I g v=u) := by
  constructor
  · intro fixed
    have inv:pull I g⁻¹ w=w := (stabilizer I w).inv_mem fixed
    have tr:=moved_flip I g edge; rw [show GroupLaw.inv g=g⁻¹ from rfl,inv] at tr
    have back:FlipsAt (system f raw) (move I g v) (move I g u) w := ⟨tr.1.symm,fun x hx=>(tr.2 x hx).symm⟩
    rcases edge_unique _ tr edge with lu|lv
    · rcases edge_unique _ back edge with ru|rv
      · exact False.elim (tr.1 (by rw [lu,ru]))
      · exact Or.inl ⟨lu,rv⟩
    · rcases edge_unique _ back edge with ru|rv
      · exact Or.inr ⟨lv,ru⟩
      · exact False.elim (tr.1 (by rw [lv,rv]))
  · intro preserve
    suffices hx:pull I g⁻¹ w=w by
      change pull I g w=w; exact (congrArg (pull I g) hx).symm.trans (pull_restore' I g w)
    by_contra bad
    have tr:=moved_flip I g edge
    have same:=edge.2 _ bad
    rcases preserve with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b] at tr; exact tr.1 same
    · rw [a,b] at tr; exact tr.1 same.symm

#print axioms cyclic_stabilizer
#print axioms edge_stabilizer
end WellNestedWordProblem.Geometry.CyclicWallTree
