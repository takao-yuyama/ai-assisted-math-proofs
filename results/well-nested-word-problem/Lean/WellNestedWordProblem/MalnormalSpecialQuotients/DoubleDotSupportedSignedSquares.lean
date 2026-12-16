import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSupportedSquares
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSignedUnit

/-! Reorienting a supported metric square puts its four actual
edge faces inside a single supported cube. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable {o : V} {S : Set (Artin E)} (inside : S ⊆ sites X o)

/-- The (unoriented) geometric edge corresponding to a
specified signed Artin step. -/
def edgeForLetter (x y : S) (d : L × Bool) (hop : y.val = x.val*letter E d) :
    SupportedCubes S (X := X) (o,0) := by
  obtain ⟨a,s⟩ := d
  cases s
  · have back : x.val = y.val*gen E a := by
      rw [hop]
      change x.val = (x.val*(gen E a)⁻¹)*gen E a
      rw [inv_mul_cancel_right]
    exact positiveEdge inside y x a back
  · exact positiveEdge inside x y a hop

omit [Finite L] in
private theorem edge_for_letter_congr {x y : S} {d d' : L × Bool} (eq : d = d')
    (h : y.val = x.val*letter E d) (h' : y.val = x.val*letter E d') :
    edgeForLetter inside x y d h = edgeForLetter inside x y d' h' := by
  subst d'
  rfl

def signedEdge {x y : S} (h : Step E x.val y.val) : SupportedCubes S (X := X) (o,0) :=
  edgeForLetter inside x y h.choose h.choose_spec

omit [Finite L] in
theorem signed_edge_eq {x y : S} (h : Step E x.val y.val) (d : L × Bool)
    (hop : y.val = x.val*letter E d) : signedEdge inside h = edgeForLetter inside x y d hop :=
  edge_for_letter_congr inside (letter_injective E (mul_left_cancel (h.choose_spec.symm.trans hop)))
    h.choose_spec hop

omit [Finite L] in
theorem signedEdge_reverse {x y : S} (h : Step E x.val y.val) :
    signedEdge inside (step_symm E h) = signedEdge inside h := by
  rcases chosen : h.choose with ⟨a,s⟩
  have forward : y.val = x.val*letter E (a,s) := by
    simpa only [chosen] using h.choose_spec
  have back : x.val = y.val*letter E (a,!s) := by rw [signed_inv,forward,mul_inv_cancel_right]
  rw [signed_edge_eq inside (step_symm E h) _ back,signed_edge_eq inside h _ forward]
  cases s <;> rfl

theorem signed_edge_ends (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {x y : S} (h : Step E x.val y.val) :
    vertex inside x ≤ signedEdge inside h ∧ vertex inside y ≤ signedEdge inside h := by
  rcases chosen : h.choose with ⟨a,s⟩
  have read : y.val = x.val*letter E (a,s) := by
    simpa only [chosen] using h.choose_spec
  rw [signed_edge_eq inside h _ read]
  cases s
  · have rev : x.val = y.val*gen E a := by
      rw [read]
      change x.val = (x.val*(gen E a)⁻¹)*gen E a
      rw [inv_mul_cancel_right]
    exact (positive_edge_ends inside sy ir y x a rev).symm
  · exact positive_edge_ends inside sy ir x y a read

/-- All four edge cells of a nondegenerate metric square in the
supported cube order lie under a common actual square. -/
theorem signed_square_roof (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {x y z w : S} (xy : Step E x.val y.val) (yw : Step E y.val w.val)
    (xz : Step E x.val z.val) (zw : Step E z.val w.val) (diff₁ : y ≠ z) (diff₂ : x ≠ w) :
    ∃ C : SupportedCubes S (X := X) (o,0),
      signedEdge inside xy ≤ C ∧ signedEdge inside yw ≤ C ∧
        signedEdge inside xz ≤ C ∧ signedEdge inside zw ≤ C := by
  obtain ⟨⟨a,s⟩,⟨b,t⟩,comm,left,lower,upper,right⟩ :=
    metric_square_letters E xy yw xz zw (fun eq => diff₂ (Subtype.ext eq)) (fun eq => diff₁ (Subtype.ext eq))
  have commute : E a b := comm.elim id (sy _ _)
  simp only [signed_edge_eq inside xy (a,s) left,signed_edge_eq inside yw (b,t) upper,
    signed_edge_eq inside xz (b,t) lower,signed_edge_eq inside zw (a,s) right]
  cases s <;> cases t
  · have r₁ : y.val = w.val*gen E b := by
      rw [upper]; exact (inv_mul_cancel_right ..).symm
    have r₂ : z.val = w.val*gen E a := by
      rw [right]; exact (inv_mul_cancel_right ..).symm
    have r₃ : x.val = y.val*gen E a := by
      rw [left]; exact (inv_mul_cancel_right ..).symm
    have r₄ : x.val = z.val*gen E b := by
      rw [lower]; exact (inv_mul_cancel_right ..).symm
    obtain ⟨C,f,g,h,j⟩ := positive_square_roof inside sy ir w z y x a b commute r₂ r₁ r₄ r₃
    exact ⟨C,j,h,g,f⟩
  · have r₁ : x.val = y.val*gen E a := by
      rw [left]; exact (inv_mul_cancel_right ..).symm
    have r₂ : z.val = w.val*gen E a := by
      rw [right]; exact (inv_mul_cancel_right ..).symm
    obtain ⟨C,f,g,h,j⟩ := positive_square_roof inside sy ir y x w z a b commute r₁ upper lower r₂
    exact ⟨C,f,h,g,j⟩
  · have r₁ : x.val = z.val*gen E b := by
      rw [lower]; exact (inv_mul_cancel_right ..).symm
    have r₂ : y.val = w.val*gen E b := by
      rw [upper]; exact (inv_mul_cancel_right ..).symm
    obtain ⟨C,f,g,h,j⟩ := positive_square_roof inside sy ir z w x y a b commute right r₁ r₂ left
    exact ⟨C,j,g,h,f⟩
  · exact positive_square_roof inside sy ir x y z w a b commute left lower upper right

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes.signed_square_roof
