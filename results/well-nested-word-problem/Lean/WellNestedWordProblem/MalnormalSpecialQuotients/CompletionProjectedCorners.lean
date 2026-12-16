import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPowerDistances
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalLift

/-! A commuting corner in the canonical completion reads as a
rectangle in the original Artin coordinates, with signed powers
along its two axes. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop} (X : Local E V)

def signedSheet (a : L) (s : Bool) : Equiv.Perm V :=
  if s then rotation (X.injective_edges a) else (rotation (X.injective_edges a)).symm

def signedDisplacement (a : L) (s : Bool) (v : V) : ℤ :=
  if s then displacement (X.injective_edges a) v
  else -displacement (X.injective_edges a) ((rotation (X.injective_edges a)).symm v)

theorem travel_signed (a : L) (s : Bool) (p : V×Artin E) :
    travel X (letter E (a,s)) p=(signedSheet X a s p.1,p.2*gen E a^(signedDisplacement X a s p.1)) := by
  cases s
  · change travel X (gen E a)⁻¹ p=_
    rw [travel_inv_gen]
    simp only [signedSheet,signedDisplacement,Bool.false_eq_true,ite_false,zpow_neg]
    rfl
  · exact travel_gen X a p

theorem signed_sheets_commute (a b : L) (s t : Bool) (comm : E a b) :
    Commute (signedSheet X a s) (signedSheet X b t) := by
  have c := rotations_commute (X.injective_edges a) (X.injective_edges b) (X.corners a b comm)
  cases s <;> cases t
  · exact c.inv_inv
  · exact c.inv_left
  · exact c.inv_right
  · exact c

theorem signed_displacement_is_constant_along_commuting_sheet
    (a b : L) (s t : Bool) (ind : Independent (X.edge b) (X.edge a)) (v : V) :
    signedDisplacement X a s (signedSheet X b t v)=signedDisplacement X a s v := by
  have same (w : V) : displacement (X.injective_edges a) (signedSheet X b t w)=
      displacement (X.injective_edges a) w := by
    cases t
    · have e := displacement_independent (X.injective_edges a) (X.injective_edges b)
        ind ((rotation (X.injective_edges b)).symm w)
      rw [Equiv.apply_symm_apply] at e
      exact e.symm
    · exact displacement_independent (X.injective_edges a) (X.injective_edges b) ind w
  cases s
  · have basic := rotations_commute (X.injective_edges b) (X.injective_edges a) ind
    have c : Commute (signedSheet X a false) (signedSheet X b t) := by
      cases t
      · exact basic.symm.inv_inv
      · exact basic.symm.inv_left
    have across := congrArg (fun f : Equiv.Perm V => f v) c.eq
    change (rotation (X.injective_edges a)).symm (signedSheet X b t v)=
      signedSheet X b t ((rotation (X.injective_edges a)).symm v) at across
    simp only [signedDisplacement,Bool.false_eq_true,ite_false,across,same]
  · exact same v

theorem completion_track_corner [Fintype L] (ir : ∀ a, ¬E a a)
    (p : V×Artin E) (g : Artin E) (a b : L) (s t : Bool) (comm : E a b) :
    ArtinHull.interval E
      (travel X (g*letter E (a,s)) p).2
      (travel X (g*letter E (a,s)*letter E (b,t)) p).2
      (travel X (g*letter E (b,t)) p).2 := by
  let q := travel X g p
  have eq : (travel X (g*letter E (a,s)*letter E (b,t)) p).2 =
      q.2*gen E a^(signedDisplacement X a s q.1)*gen E b^(signedDisplacement X b t q.1) := by
    rw [travel_mul,travel_mul,travel_signed,travel_signed]
    change q.2*gen E a^(signedDisplacement X a s q.1)*
      gen E b^(signedDisplacement X b t (signedSheet X a s q.1))=_
    rw [signed_displacement_is_constant_along_commuting_sheet X b a t s (X.corners a b comm)]
  rw [eq,travel_mul,travel_signed,travel_mul,travel_signed]
  have ne : a≠b := by intro same; subst b; exact ir a comm
  exact artin_rectangle_corner_interval E ne comm
    q.2 (signedDisplacement X a s q.1) (signedDisplacement X b t q.1)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.completion_track_corner
