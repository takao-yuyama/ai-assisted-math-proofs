import WellNestedWordProblem.MalnormalSpecialQuotients.CoreLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.SignedCompletionChart

/-! Read a path in two local models at once. The two geometric
displacements and the image in a common target are retained. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

noncomputable section

variable {L M A B U V W Z : Type} [Group Z]
variable {E : L → L → Prop} {F : M → M → Prop}
variable {R : A → A → Prop} {S : B → B → Prop}
variable (X : Local E U) (P : Local R V) (Q : Local S W)
variable (left : U → V) (right : U → W) (height : U → Artin F)
variable (readP : Artin R →* Artin E) (readQ : Artin S →* Artin F)
variable (φ : Artin R →* Z) (ψ : Artin S →* Z)

theorem reading_two_projected_paths
    (align : ∀ {a x y}, X.edge a x y →
      ∃ c d,Path P (left x) c (left y) ∧ Path Q (right x) d (right y) ∧
        readP c=gen E a ∧ height y=height x*readQ d ∧ φ c=ψ d)
    {x y : U} {g : Artin E} (path : Path X x g y) :
    ∃ c d,Path P (left x) c (left y) ∧ Path Q (right x) d (right y) ∧
      readP c=g ∧ height y=height x*readQ d ∧ φ c=ψ d := by
  induction path with
  | nil => exact ⟨1,1,.nil _, .nil _,map_one _,by rw [map_one,mul_one],(map_one _).trans (map_one _).symm⟩
  | plus a _ edge ih =>
    obtain ⟨u,v,p,q,h₁,h₂,h₃⟩ := ih
    obtain ⟨c,d,p',q',r₁,r₂,r₃⟩ := align edge
    exact ⟨u*c,v*d,p.append p',q.append q',by rw [map_mul,h₁,r₁],
      by rw [map_mul,←mul_assoc,←h₂,←r₂],by rw [map_mul,map_mul,h₃,r₃]⟩
  | minus a _ edge ih =>
    obtain ⟨u,v,p,q,h₁,h₂,h₃⟩ := ih
    obtain ⟨c,d,p',q',r₁,r₂,r₃⟩ := align edge
    exact ⟨u*c⁻¹,v*d⁻¹,p.append p'.reverse,q.append q'.reverse,by rw [map_mul,map_inv,h₁,r₁],
      by rw [map_mul,map_inv,←mul_assoc,←h₂,r₂,mul_inv_cancel_right],
      by rw [map_mul,map_mul,map_inv,map_inv,h₃,r₃]⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.reading_two_projected_paths
