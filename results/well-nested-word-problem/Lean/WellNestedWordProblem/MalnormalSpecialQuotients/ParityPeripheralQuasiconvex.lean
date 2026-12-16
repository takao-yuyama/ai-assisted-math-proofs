import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedCocompactness
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedQuasiconvexReturn

/-! All peripheral stabilizers of the parity cover are quasiconvex
in the marked model. Their orbits are coarsely the convex red carriers. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} (o : V) {ev : T → G}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X)
variable (p : PeripheralFrame X o Z) [∀ i, Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))

private abbrev Deck := End (Foot (X := X) (o,0))

include loops_at in
theorem red_peripheral_word_quasiconvex (m : Marking ev) (C K : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (local_hyp : Rips.FourPoint (metric X o) K)
    (c : Coset P) :
    letI := redLabelAction o e P
    ∃ R : ℕ, IsQuasiconvex m
      ((MulAction.stabilizer (Deck (X := X) o) c).map (originalDeckHom X o e)) R := by
  let _ : MulAction (Deck (X := X) o) (Coset P) := redLabelAction o e P
  let _ : MulAction (Deck (X := X) o) (sites X o) := developedDeckAction o
  let Y := peripheralSupport X o e P Z p c
  let H := MulAction.stabilizer (Deck (X := X) o) c
  obtain ⟨base,inside⟩ := peripheral_support_nonempty X o e P Z p c
  obtain ⟨R,near⟩ := red_carrier_near_stabilizer o e P Z p loops_at base c
  let S := Set.range (fun h : H => h.val • base)
  have conv : SetConvex (metric X o) Y 0 := by
    intro a first last i hi
    exact ⟨a.v i,peripheral_support_convex X o e P Z p c a first last i hi,((metric X o).refl _).le⟩
  have qc : SetConvex (metric X o) S (4*R+K) := by
    have close := hausdorff (geodesic X o) K local_hyp Y S 0 R conv (by
      rintro _ ⟨g,rfl⟩
      have fixed : g.val • c = c := g.property
      have moved := deck_moves_peripheral_support o e P Z p loops_at g.val c base inside
      have keep : g.val • base ∈ peripheralSupport X o e P Z p c := fixed ▸ moved
      exact ⟨g.val • base,keep,by simp only [(metric X o).refl,Nat.zero_le]⟩) (by
      intro x hx
      obtain ⟨g,close⟩ := near hx
      exact ⟨g.val • base,⟨g,rfl⟩,close⟩)
    simpa only [Nat.zero_add] using close
  exact word_quasiconvex_of_deck_orbit X o e m C K hyp local_hyp H base _ qc

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_peripheral_word_quasiconvex
