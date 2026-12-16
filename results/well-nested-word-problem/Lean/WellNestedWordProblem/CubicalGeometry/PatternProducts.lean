import WellNestedWordProblem.CubicalGeometry.QuotientPatterns
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G A I:Type} [GroupLaw G] [Group A]

def patternSet (H:I→Subgroup G) (π:G→*A):G⊕I→Set A
  | .inl g=>{π g}
  | .inr i=>(H i).map π

theorem product_witness (H:I→Subgroup G) (π:G→*A) (w:Pattern G I) (z:A):
    z∈(w.map (patternSet H π)).prod ↔
      ∃s:List (Factor H),s.map Factor.tag=w ∧ π (s.map factorValue).prod=z:=by
  induction w generalizing z with
  | nil=>
    change z∈(1:Set A) ↔ _
    constructor
    · intro hz
      exact ⟨[],rfl,by simpa using (show z=1 from hz).symm⟩
    · rintro ⟨s,tag,read⟩
      obtain rfl : s=[]:=List.map_eq_nil_iff.mp tag
      simpa using read.symm
  | cons a w ih=>
    have first (y:A):y∈patternSet H π a ↔ ∃b:Factor H,Factor.tag b=a ∧ π (factorValue b)=y:=by
      rcases a with g|i
      · constructor
        · rintro rfl; exact ⟨.inl g,rfl,rfl⟩
        · rintro ⟨b,eq,h⟩
          rcases b with r|⟨j,r⟩
          · obtain rfl:=Sum.inl.inj eq; exact h.symm
          · contradiction
      · constructor
        · rintro ⟨g,mem,rfl⟩; exact ⟨.inr ⟨i,⟨g,mem⟩⟩,rfl,rfl⟩
        · rintro ⟨b,eq,h⟩
          rcases b with r|⟨j,r⟩
          · contradiction
          · obtain rfl:=Sum.inr.inj eq; exact ⟨r.val,r.property,h⟩
    change z∈patternSet H π a*(w.map (patternSet H π)).prod ↔ _
    constructor
    · rintro ⟨x,mx,y,my,rfl⟩
      obtain ⟨b,hb,rfl⟩:=(first x).mp mx
      obtain ⟨s,hs,rfl⟩:=(ih y).mp my
      exact ⟨b::s,by simp [hb,hs],by simp⟩
    · rintro ⟨s,eq,read⟩
      cases s with
      | nil=>contradiction
      | cons b s=>
        obtain ⟨eb,es⟩:=List.cons.inj eq
        exact ⟨_,(first _).mpr ⟨b,eb,rfl⟩,_,(ih _).mpr ⟨s,es,rfl⟩,by simpa using read⟩

theorem values_iff_product (H:I→Subgroup G) (π:G→*A) (w:Pattern G I):
    Values H w π ↔ (1:A)∈(w.map (patternSet H π)).prod:=(product_witness H π w 1).symm

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.values_iff_product
