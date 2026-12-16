import WellNestedWordProblem.CubicalGeometry.AllHeightEmbeddedCells

/-! Finite alternating products of prescribed constants and subgroup
variables. Nonmembership survives a deep quotient, so the same finite
list of tests can be carried through a whole chain of fillings. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G A I : Type} [GroupLaw G] [GroupLaw A]

abbrev Pattern (G I:Type):=List (G⊕I)
def pushPattern (π:G→*A) (w:Pattern G I):Pattern A I:=w.map (Sum.map π id)

def Factor.tag {H:I→Subgroup G} : Factor H → G⊕I
  | .inl g=>.inl g
  | .inr ⟨i,_⟩=>.inr i

def Feasible (H:I→Subgroup G) (w:Pattern G I):Prop:=
  ∃s:List (Factor H),s.map Factor.tag=w ∧ (s.map factorValue).prod=1

def Values {B:Type} [Group B] (H:I→Subgroup G) (w:Pattern G I) (π:G→*B) : Prop :=
  ∃s:List (Factor H),s.map Factor.tag=w ∧ π (s.map factorValue).prod=1

variable (H:I→Subgroup G) (π:G→*A)

def Factor.project : Factor H→Factor (fun i=>(H i).map π)
  | .inl g=>.inl (π g)
  | .inr ⟨i,h⟩=>.inr ⟨i,⟨π h.val,h.val,h.property,rfl⟩⟩
theorem Factor.project_value (a:Factor H):factorValue (Factor.project H π a)=π (factorValue a):=by rcases a with _|⟨_,_⟩ <;> rfl
theorem Factor.project_tag (a:Factor H):Factor.tag (Factor.project H π a)=Sum.map π id (Factor.tag a):=by rcases a with _|⟨_,_⟩ <;> rfl

private theorem liftFactor (x:G⊕I) (b:Factor (fun i=>(H i).map π)) (eq:Factor.tag b=Sum.map π id x) :
    ∃a:Factor H, Factor.tag a=x ∧ Factor.project H π a=b:=by
  rcases x with g|i <;> rcases b with z|⟨j,z⟩ <;> simp [Factor.tag] at eq
  · exact ⟨.inl g,rfl,congrArg Sum.inl eq.symm⟩
  · subst j
    obtain ⟨h,mem,same⟩:=z.property
    obtain rfl : (⟨π h,h,mem,rfl⟩:(H i).map π)=z:=Subtype.ext same
    exact ⟨.inr ⟨i,⟨h,mem⟩⟩,rfl,rfl⟩

theorem liftFactors (w:Pattern G I) (t:List (Factor (fun i=>(H i).map π))) (eq:t.map Factor.tag=pushPattern π w) :
    ∃s:List (Factor H),s.map Factor.tag=w ∧ s.map (Factor.project H π)=t:=by
  induction w generalizing t with
  | nil=>simp [pushPattern] at eq; subst t; exact ⟨[],rfl,rfl⟩
  | cons x w ih=>
    cases t with
    | nil=>simp [pushPattern] at eq
    | cons b t=>
      obtain ⟨e,es⟩:=List.cons.inj eq
      obtain ⟨a,ha,hb⟩:=liftFactor H π x b e
      obtain ⟨s,hs,ht⟩:=ih t es
      exact ⟨a::s,by simp [ha,hs],by simp [hb,ht]⟩

theorem composite_values {B:Type} [Group B] (H:I→Subgroup G) (π:G→*A) (θ:A→*B) (w:Pattern G I) :
    Values (fun i=>(H i).map π) (pushPattern π w) θ ↔ Values H w (θ.comp π) := by
  classical
  constructor
  · rintro ⟨t,eq,kill⟩
    obtain ⟨s,hs,rfl⟩:=liftFactors H π w t eq
    refine ⟨s,hs,?_⟩
    simpa [MonoidHom.comp_apply,map_list_prod,List.map_map,Function.comp_def,Factor.project_value] using kill
  · rintro ⟨s,rfl,kill⟩
    exact ⟨s.map (Factor.project H π),by simp [pushPattern,List.map_map,Function.comp_def,Factor.project_tag],
      by simpa [MonoidHom.comp_apply,map_list_prod,List.map_map,Function.comp_def,Factor.project_value] using kill⟩

theorem image_values (H:I→Subgroup G) (π:G→*A) (w:Pattern G I) :
    Feasible (fun i=>(H i).map π) (pushPattern π w) ↔ Values H w π :=
  composite_values H π (MonoidHom.id A) w

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.image_values
