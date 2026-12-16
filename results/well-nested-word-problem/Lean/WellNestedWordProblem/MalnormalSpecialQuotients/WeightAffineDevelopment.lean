import WellNestedWordProblem.MalnormalSpecialQuotients.LabeledDevelopmentEquiv
import WellNestedWordProblem.MalnormalSpecialQuotients.SignedArtinEquiv

/-! A move preserving the graph while permuting its signed
labels acts affinely on the integrated Artin coordinates.
The affine term is read at the base vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.CubicalGeometry.SquarePaths
variable {V A : Type} [Group A]

theorem affine_coordinates_of_weight_transport (B : Graded V) (o : V)
    (root : ∀ x,B.level x=0 → x=o) (dev : V→A) (weight : V→V→A)
    (step : ∀ {x y},B.edge x y → dev y=dev x*weight x y)
    (move : V→V) (moves : ∀ {x y},B.edge x y → B.edge (move x) (move y))
    (φ : A→*A) (natural : ∀ {x y},B.edge x y → weight (move x) (move y)=φ (weight x y)) :
    ∀ x,dev (move x)=(dev (move o)*(φ (dev o))⁻¹)*φ (dev x) := by
  have claim (n : ℕ) (x : V) (hx : B.level x=n) :
      dev (move x)=(dev (move o)*(φ (dev o))⁻¹)*φ (dev x) := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases zero : n=0
      · obtain rfl := root x (hx.trans zero)
        rw [inv_mul_cancel_right]
      · obtain ⟨y,edge,lower⟩ := B.down x (hx.symm ▸ zero)
        rw [step (moves edge),natural edge,ih (B.level y) (by omega) y rfl,
          step edge,map_mul,mul_assoc]
  exact fun x=>claim _ x rfl

theorem signed_weights_affine_on_graded_development {L : Type} {E : L→L→Prop}
    (B : Graded V) (o : V) (root : ∀ x,B.level x=0 → x=o)
    (weight : V→V→Artin E) (closed : Closed B weight)
    (move : V→V) (moves : ∀ {x y},B.edge x y → B.edge (move x) (move y))
    (e : L≃L) (s : L→Bool) (valid : ∀ a b,E a b ↔ E (e a) (e b))
    (natural : ∀ {x y},B.edge x y →
      weight (move x) (move y)=ArtinWords.signedArtinEquiv e s valid (weight x y)) :
    let dev := potential B weight
    let φ := ArtinWords.signedArtinEquiv e s valid
    ∀ x,dev (move x)=(dev (move o)*(φ (dev o))⁻¹)*φ (dev x) :=
  affine_coordinates_of_weight_transport B o root (potential B weight) weight
    (fun {_ _} edge=>(integrate B weight closed edge).symm) move moves
    (ArtinWords.signedArtinEquiv e s valid).toMonoidHom natural

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.signed_weights_affine_on_graded_development
