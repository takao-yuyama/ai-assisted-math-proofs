import WellNestedWordProblem.CubicalGeometry.FillingQuasiconvexProducts
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G T I A:Type} [GroupLaw G] [Group A] {ev:T→G}

def LiftProducts (m:Marking ev) (H:I→Subgroup G) (π:G→*A) (K:(i:I)→Subgroup (H i)) (L B:Nat):Prop:=
  ∀s:List (Factor H),s.length≤L → (s.map (factorCost m)).sum≤B → π (s.map factorValue).prod=1 →
    ∃z:List G,List.Forall₂ (fun a g=>g∈factorSet π K a) s z ∧ z.prod=1

theorem LiftProducts.mono {m:Marking ev} {H:I→Subgroup G} {π:G→*A} {K:(i:I)→Subgroup (H i)}
    {L B l b:Nat} (h:LiftProducts m H π K L B) (len:l≤L) (cost:b≤B):LiftProducts m H π K l b:=
  fun s hs hb=>h s (hs.trans len) (hb.trans cost)
end WellNestedWordProblem.CubicalGeometry.Depth
