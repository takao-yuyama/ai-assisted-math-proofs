import WellNestedWordProblem.MalnormalSpecialQuotients.SharedWallsProjection

/-! Artin translations act on physical wall cosets and preserve
separation of vertices by a wall, even when the chosen Boolean
name of a side changes. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
variable {L : Type} {E : L → L → Prop}
noncomputable section

def translateIndex (E : L → L → Prop) (a : L) (g : Artin E) (q : Index E a) : Index E a :=
  Quotient.liftOn q (fun z => QuotientGroup.mk (g*z)) (fun x y h => by
    apply QuotientGroup.eq.mpr
    have e : x⁻¹*y∈linkGroup E a := QuotientGroup.leftRel_apply.mp h
    rwa [show (g*x)⁻¹*(g*y)=x⁻¹*y by group])

@[simp] theorem translate_index_mk (a : L) (g x : Artin E) :
    translateIndex E a g (QuotientGroup.mk x)=QuotientGroup.mk (g*x) := rfl

theorem translate_index_one (a : L) (q : Index E a) : translateIndex E a (1:Artin E) q=q := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  rw [translate_index_mk,one_mul]

theorem translate_index_mul (a : L) (g h : Artin E) (q : Index E a) :
    translateIndex E a (g*h) q=translateIndex E a g (translateIndex E a h q) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  simp only [translate_index_mk,mul_assoc]

instance wallTranslation (E : L → L → Prop) : MulAction (Artin E) (PhysicalWall E) where
  smul g w := ⟨w.1,translateIndex E w.1 g w.2⟩
  one_smul w := by rcases w with ⟨a,q⟩; exact congrArg (Sigma.mk a) (translate_index_one a q)
  mul_smul g h w := by rcases w with ⟨a,q⟩; exact congrArg (Sigma.mk a) (translate_index_mul a g h q)

theorem crossing_translate (a : L) (g : Artin E) (q : Index E a) (b : L) (s : Bool) (x : Artin E) :
    crossesPhysical E a (translateIndex E a g q) b s (g*x) ↔ crossesPhysical E a q b s x := by
  have orig : origin E a (g*x) s=g*origin E a x s := by cases s <;> simp [origin,mul_assoc]
  unfold crossesPhysical
  rw [orig,←translate_index_mk]
  constructor
  · rintro ⟨eq,h⟩
    have back := congrArg (translateIndex E a g⁻¹) h
    simp only [←translate_index_mul,inv_mul_cancel,translate_index_one] at back
    exact ⟨eq,back⟩
  · rintro ⟨eq,h⟩
    exact ⟨eq,congrArg (translateIndex E a g) h⟩

private theorem translated_parity_along_word (a : L) (g : Artin E) (q : Index E a) (x : Artin E)
    (w : Word L) :
    Bool.xor (physicalSide E a (translateIndex E a g q) (g*(x*eval E w))) (physicalSide E a q (x*eval E w)) =
      Bool.xor (physicalSide E a (translateIndex E a g q) (g*x)) (physicalSide E a q x) := by
  classical
  induction w generalizing x with
  | nil => simp only [nil_eval,mul_one]
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    rw [cons_eval,←mul_assoc x,ih,←mul_assoc g x]
    have eq := crossing_translate (E := E) a g q b s x
    rw [physical_side_step E a _ (g*x) b s,physical_side_step E a q x b s]
    simp only [eq]
    by_cases hit : crossesPhysical E a q b s x
    · simp only [hit,ite_true]
      cases physicalSide E a (translateIndex E a g q) (g*x) <;> cases physicalSide E a q x <;> decide
    · simp only [hit,ite_false]

theorem physical_separation_translate (a : L) (g : Artin E) (q : Index E a) (x y : Artin E) :
    (physicalSide E a (translateIndex E a g q) (g*x) ≠ physicalSide E a (translateIndex E a g q) (g*y)) ↔
      physicalSide E a q x ≠ physicalSide E a q y := by
  obtain ⟨w,read,_,_⟩ := geodesic_word E x y
  have atEnd : x*eval E w=y := by rw [read,mul_inv_cancel_left]
  have xorEq := translated_parity_along_word a g q x w
  rw [atEnd] at xorEq
  cases h₁ : physicalSide E a (translateIndex E a g q) (g*x) <;>
    cases h₂ : physicalSide E a (translateIndex E a g q) (g*y) <;>
    cases h₃ : physicalSide E a q x <;> cases h₄ : physicalSide E a q y <;>
    simp_all

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wallTranslation
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_separation_translate
