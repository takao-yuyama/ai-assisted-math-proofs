import WellNestedWordProblem.CubicalGeometry.FinitePatternCatalog
import WellNestedWordProblem.CubicalGeometry.ProductControl

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G T I A:Type} [GroupLaw G] [Group A] [Fintype I] {ev:T→G}

private theorem same_factors {H:I→Subgroup G} (π:G→*A) (s r:List (Factor H))
    (tag:r.map Factor.tag=s.map Factor.tag) (coords:entries π r=entries π s):
    List.Forall₂ (fun a g=>g∈factorSet π (fun _=>⊤) a) s (r.map factorValue):=by
  induction s generalizing r with
  | nil=>obtain rfl : r=[]:=List.map_eq_nil_iff.mp tag; exact .nil
  | cons a s ih=>
    cases r with
    | nil=>contradiction
    | cons b r=>
      obtain ⟨ab,eq⟩:=List.cons.inj tag
      obtain ⟨ba,es⟩:=List.cons.inj coords
      apply List.Forall₂.cons _ (ih r eq es)
      rcases a with g|⟨i,h⟩ <;> rcases b with z|⟨j,u⟩
      · exact Sum.inl.inj ab
      · contradiction
      · contradiction
      · obtain rfl:=Sum.inr.inj ab
        exact ⟨u,rfl,Subgroup.mem_top _,ba⟩

theorem lifts_of_catalog (m:Marking ev) (H:I→Subgroup G) (π:G→*A) (L B:Nat)
    (exact_:∀w∈boundedWords (alphabet m I B) L,ExactPattern H w π):
    LiftProducts m H π (fun _=>⊤) L B:=by
  intro s short cost killed
  obtain ⟨r,rt,one,eq⟩:=exact_ _ (catalog_contains m H s short cost) s rfl killed
  exact ⟨r.map factorValue,same_factors π s r rt eq,one⟩

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.lifts_of_catalog
