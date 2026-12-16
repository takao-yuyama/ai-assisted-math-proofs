import WellNestedWordProblem.CubicalGeometry.HeightInductionStep

/-! Height induction for a finite quasiconvex family with local special
quotient hypotheses. The final hyperbolic quotient has finite images
of all the given subgroups and preserves a prescribed finite list of
alternating-product nonmembership tests. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {I G T:Type} [Fintype I] [GroupLaw G] {ev:T→G}

def FinitePeripheralQuotient (H:I→Subgroup G) (tests:Finset (Pattern G I)):Prop:=
  ∃(A:Type) (gr:GroupLaw A),letI:=gr
    ∃π:G→*A,Function.Surjective π ∧ (∃(B:Type) (e:B→A) (v:Marking e) (δ:Nat),Rips.FourPoint (wordDistance v) δ) ∧
      (∀i,Finite ((H i).map π)) ∧ LocallyGenerated H π ∧ ∀w∈tests,ExactPattern H w π

private theorem induction_on_height {P:GroupProperty} (cls:LocalFillingClass P) (b:Nat):
    ∀{G T:Type} [GroupLaw G] {ev:T→G} (m:Marking ev) (C:Nat),Rips.FourPoint (wordDistance m) C →
    ∀(H:I→Subgroup G),(∀i,∃Q,IsQuasiconvex m (H i) Q) → (∀i,P (H i) (H i).toGroup) →
    HeightAtMost H b → ∀tests,FinitePeripheralQuotient H tests:=by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih=>
    intro G T grp ev m C hyp H qc good height tests
    by_cases final_:∀i,Finite (H i)
    · refine ⟨G,grp,MonoidHom.id G,Function.surjective_id,⟨T,ev,m,C,hyp⟩,?_,LocallyGenerated.id H,?_⟩
      · simpa using final_
      · intro w _; exact ExactPattern.id H w
    · push Not at final_
      obtain ⟨i,live⟩:=final_
      obtain ⟨Q,uniform⟩:=uniform_convexity m H qc
      obtain ⟨F⟩:=induced_family m C Q hyp H uniform i live
      obtain ⟨c,mem⟩:=F.nonempty_configs
      obtain ⟨size,inf_⟩:=F.maximal c mem
      have small:F.depth-1<b:=by
        have le:=height c inf_
        have pos:=F.positive
        omega
      obtain ⟨A,grpA,step⟩:=height_step cls m C hyp qc good F tests
      let _:=grpA
      obtain ⟨π,onto,⟨B,e,v,δ,hyper,convex⟩,drop,good',gen,safe⟩:=step
      let H' (j:I):=(H j).map π
      obtain ⟨Z,grpZ,res⟩:=ih _ small v δ hyper H' convex good' drop (tests.image (pushPattern π))
      let _:=grpZ
      obtain ⟨θ,sur,geometry,finite_,gen',pres⟩:=res
      refine ⟨Z,grpZ,θ.comp π,sur.comp onto,geometry,?_,LocallyGenerated.comp onto gen gen',?_⟩
      · intro j
        rw [←Subgroup.map_map]
        exact finite_ j
      · intro w mem
        exact (safe w mem).comp (pres _ (Finset.mem_image_of_mem _ mem))

theorem finite_peripheral_quotient {P:GroupProperty} (cls:LocalFillingClass P) (m:Marking ev) (C:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (H:I→Subgroup G) (qc:∀i,∃Q,IsQuasiconvex m (H i) Q)
    (good:∀i,P (H i) (H i).toGroup) (tests:Finset (Pattern G I)):
    FinitePeripheralQuotient H tests:=by
  classical
  obtain ⟨Q,cv⟩:=uniform_convexity m H qc
  obtain ⟨W,all_⟩:=coset_window m C Q hyp H cv
  apply induction_on_height cls W.card m C hyp H qc good _ tests
  intro dec c live
  obtain ⟨g,inc⟩:=all_ c live
  simpa using (Finset.card_le_card inc)

#print axioms finite_peripheral_quotient
end WellNestedWordProblem.CubicalGeometry.Depth
