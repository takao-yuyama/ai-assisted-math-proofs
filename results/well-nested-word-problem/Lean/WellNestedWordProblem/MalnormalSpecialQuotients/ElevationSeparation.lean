import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualMalnormality
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCarriers
import WellNestedWordProblem.MalnormalSpecialQuotients.ParabolicRetracts
import WellNestedWordProblem.MalnormalSpecialQuotients.SpecialCovers

/-! In one finite normal cover, distinct translates of a given
separable subgroup coset cannot come within a prescribed word
distance. This applies simultaneously to every reachable
hyperplane carrier of a finite Salvetti local map. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G}

theorem separated_elevations [Fintype I] (m:Marking ev) (H:I→Subgroup G) (closed:∀i,Separates (H i))
    (R:Nat) (given:FiniteIndexNormalSubgroup G) :
    ∃K:FiniteIndexNormalSubgroup G,K.toSubgroup≤given.toSubgroup ∧
      ∀i (g k:G),k∈K → ∀a b:H i,(wordDistance m).d (g*a.val) (k*g*b.val)≤R → g⁻¹*k*g∈H i := by
  classical
  let ball:=(MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  let bad (i:I):=ball.filter (fun x=>x∉H i)
  choose M idx inc avoid using fun i=>separates_finite (H i) (closed i) (bad i) (fun x h=>(Finset.mem_filter.mp h).2)
  let A:=⨅i,M i
  let _ : A.FiniteIndex:=Subgroup.finiteIndex_iInf idx
  let K:=given⊓FiniteIndexNormalSubgroup.ofSubgroup A.normalCore
  refine ⟨K,fun _ h=>h.1,?_⟩
  intro i g k member a b close
  let z:=g⁻¹*k*g
  have kin:z∈K:=by change g⁻¹*k*g∈K.toSubgroup; simpa only [inv_inv] using K.isNormal'.conj_mem k member g⁻¹
  let t:=a.val⁻¹*z*b.val
  have tin:t∈ball:=by
    apply List.mem_toFinset.mpr
    apply MullerSchupp.Treewidth.contains_ball
    change m.norm.len ((1:G)⁻¹*t)≤R
    rw [inv_one,one_mul]
    change m.norm.len ((g*a.val)⁻¹*(k*g*b.val))≤R at close
    simpa only [t,z,mul_inv_rev,mul_assoc] using close
  have zmem:z∈M i:=Subgroup.mem_iInf.mp (A.normalCore_le kin.2) i
  have tmem:t∈M i:=(M i).mul_mem ((M i).mul_mem ((M i).inv_mem (inc i a.property)) zmem) (inc i b.property)
  have target:t∈H i:=by
    by_contra away
    exact avoid i t (Finset.mem_filter.mpr ⟨tin,away⟩) tmem
  have all: a.val*t*b.val⁻¹∈H i:=(H i).mul_mem ((H i).mul_mem a.property target) ((H i).inv_mem b.property)
  rwa [show a.val*t*b.val⁻¹=z by dsimp [t]; group] at all

namespace DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction
variable {L V:Type} [Finite L] [Finite V] {E:L→L→Prop} (X:Local E V) (o:V)

abbrev Supported := {edge:Original X // ∃g,Path X o g edge.val.2.1}

noncomputable def carrierGroup (q:Supported X o) : Subgroup (loops X o) :=
  conjugatedAt (link E q.val.val.1) X o q.property.choose

theorem carrier_separable (q:Supported X o) : Separates (carrierGroup X o q) := by
  let _:= (Artin.good_artin L E).1
  let _ : Group.ResiduallyFinite (loops X o):=inferInstance
  obtain ⟨K,idx,inc,r,fix⟩:=parabolic_retract (link E q.val.val.1) X o q.property.choose_spec
  exact virtual_retract_separates (carrierGroup X o q) K inc r fix

#print axioms carrier_separable
end DoubleDot
#print axioms separated_elevations
end WellNestedWordProblem.MalnormalSpecialQuotients

