import WellNestedWordProblem.CubicalGeometry.LocalFillingClass
import WellNestedWordProblem.CubicalGeometry.FillingPatternTests
import WellNestedWordProblem.CubicalGeometry.CompositeLocalKernels

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {I G T:Type} [Fintype I] [GroupLaw G] {ev:T→G} {H:I→Subgroup G}

def HeightAtMost {A:Type} [Group A] (H:I→Subgroup A) (b:Nat):Prop:=
  ∀[DecidableEq (Coset H)] (c:Finset (Coset H)),Infinite (pointwise A c) → c.card≤b

theorem height_step {P:GroupProperty} (cls:LocalFillingClass P) (m:Marking ev) (C:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (qc:∀i,∃Q,IsQuasiconvex m (H i) Q)
    (good:∀i,P (H i) (H i).toGroup) [DecidableEq (Coset H)] (F:Family H) (tests:Finset (Pattern G I)) :
    ∃(A:Type) (gr:GroupLaw A),letI:=gr
      ∃(π:G→*A),Function.Surjective π ∧
      (∃(B:Type) (e:B→A) (v:Marking e) (δ:Nat),Rips.FourPoint (wordDistance v) δ ∧
        ∀i,∃Q,IsQuasiconvex v ((H i).map π) Q) ∧
      HeightAtMost (fun i=>(H i).map π) (F.depth-1) ∧
      (∀i,P ((H i).map π) ((H i).map π).toGroup) ∧ LocallyGenerated H π ∧
      ∀w∈tests,ExactPattern H w π:=by
  classical
  let B:=tests.sup (patternCost m)
  obtain ⟨d,δ,R,geometry⟩:=quotient_family_geometry m C hyp qc F
  obtain ⟨k,products⟩:=product_depth_of_quasiconvex m C hyp qc F B
  obtain ⟨f,deep,drop,_,stable⟩:=class_filling cls m C hyp qc good F (fun _=>⊤) (fun _=>∅) (by simp) 0 (max d k)
  let A:=G⧸f.kernel
  let π:=QuotientGroup.mk' f.kernel
  let gr:GroupLaw A:=WNPlane.projectInstance
  have projected:=geometry f (deep.mono (Nat.le_max_left ..))
  have law:=products f (deep.mono (Nat.le_max_right ..))
  let transfer (s:Group A):Prop:=letI:=s
    ∃ρ:G→*A,(∀g,ρ g=π g) ∧ Function.Surjective ρ ∧ HeightAtMost (fun i=>(H i).map ρ) (F.depth-1) ∧
      (∀i,P ((H i).map ρ) ((H i).map ρ).toGroup) ∧ LocallyGenerated H ρ ∧ ∀w∈tests,ExactPattern H w ρ
  have original:transfer (QuotientGroup.Quotient.group f.kernel):=by
    refine ⟨π,fun _=>rfl,QuotientGroup.mk'_surjective _,?_,stable,f.locally_generated,?_⟩
    · intro dec c big
      exact Nat.le_pred_of_lt (drop c big)
    · intro w mem
      exact law.exact_pattern w (Finset.le_sup (f:=patternCost m) mem)
  let _:=gr
  have same:QuotientGroup.Quotient.group f.kernel=Electric.Combing.toGroup A:=Group.ext rfl
  obtain ⟨ρ,eq,sur,lower,local_,gen,pres⟩:=(congrArg transfer same).mp original
  obtain ⟨σ,agree,B',value,v,hyper,convex⟩:=projected
  have eq':σ=ρ:=MonoidHom.ext (fun x=>(agree x).trans (eq x).symm)
  subst σ
  exact ⟨A,gr,ρ,sur,⟨B',value,v,δ,hyper,fun i=>⟨R,convex i⟩⟩,lower,local_,gen,pres⟩

#print axioms height_step
end WellNestedWordProblem.CubicalGeometry.Depth
