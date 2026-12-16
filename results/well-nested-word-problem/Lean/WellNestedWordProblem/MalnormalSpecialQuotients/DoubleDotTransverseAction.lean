import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTransverseArrangement
import WellNestedWordProblem.MalnormalSpecialQuotients.SelectedFullCarriers
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotParity

/-! The actual transverse contact graph is preserved by the deck
group of the parity cover, acting on both physical carrier labels. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable (o : V)

private abbrev Based := End (Foot (X := X) (o,0))

/-- No nonidentity deck loop has trivial displacement. -/
theorem ambient_deck_injective (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) :
    Function.Injective (ambientDeckHom (X := X) o) := by
  intro g h eq
  apply labelMap_injective sy ir (o,0)
  exact Subtype.ext (congrArg (fun z : loops X o => z.val) eq)

/-- The ambient loops read by based face paths are precisely those
with zero parity. -/
theorem ambient_deck_range :
    (ambientDeckHom (X := X) o).range = (DoubleDot.parity X o).ker := by
  ext x
  rw [DoubleDot.kernel_path]
  constructor
  · rintro ⟨g,rfl⟩
    exact (labelMap (o,0) g).property
  · intro h
    obtain ⟨g,read⟩ := labelMap_surjective (o,0) ⟨x.val,h⟩
    exact ⟨g,Subtype.ext (congrArg (fun z : loops (cover X) (o,0) => z.val) read)⟩

/-- The developed deck action is proper and preserves word distance. -/
theorem developed_deck_proper (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) (root : sites X o) :
    letI := developedDeckAction (X := X) o
    ∀ R : ℕ, {g : Based (X := X) o | (metric X o).d root (g • root) ≤ R}.Finite := by
  let h : Based (X := X) o → sites X o := fun g =>
    @SMul.smul _ _ (developedDeckAction (X := X) o).toSMul g root
  have inject : Function.Injective h := by
    intro g k eq
    apply ambient_deck_injective o sy ir
    apply Subtype.ext
    have eq' : word g*root.val = word k*root.val := congrArg Subtype.val eq
    exact mul_right_cancel eq'
  intro R
  exact (ball_finite X o root R).preimage inject.injOn

omit [Finite V] in
theorem developed_deck_isometric (g : Based (X := X) o) (x y : sites X o) :
    letI := developedDeckAction (X := X) o
    (metric X o).d (g • x) (g • y) = (metric X o).d x y :=
  translate_dist (word g) x.val y.val

variable {G I : Type} [GroupLaw G]
variable (e : G ≃* loops X o) (P : I → Subgroup G)

/-- The deck action on peripheral cosets is restriction of the
original marked group action. -/
@[instance_reducible] def redLabelAction : MulAction (Based (X := X) o) (Coset P) :=
  MulAction.compHom (Coset P) (e.symm.toMonoidHom.comp (ambientDeckHom o))

variable (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))

omit [Fintype L] [Finite V] in
include loops_at in
theorem deck_moves_peripheral_support (g : Based (X := X) o) (c : Coset P) (x : sites X o)
    (hx : x ∈ peripheralSupport X o e P Z p c) :
    letI := developedDeckAction (X := X) o
    letI := redLabelAction o e P
    g • x ∈ peripheralSupport X o e P Z p (g • c) := by
  let h : G := e.symm (ambientDeckHom o g)
  have read : inclusion X o e h = word g := by
    change (e (e.symm (ambientDeckHom o g))).val = _
    exact congrArg Subtype.val (e.apply_symm_apply (ambientDeckHom o g))
  exact move_peripheral_support X o e P Z p loops_at h c
    ((congrArg (· * x.val) read).trans (developed_deck_coordinate o g x).symm) hx

variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include loops_at in
theorem transverse_contact_moves (g : Based (X := X) o)
    (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (touch : transverseContact o a e P Z p b c) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := redLabelAction o e P
    transverseContact o a e P Z p (g • b) (g • c) := by
  let _ : MulAction (Based (X := X) o) (EdgeCarrierLabel (D := D) (t := t) o a) := edgeLabelAction o a sy ir
  let _ : MulAction (Based (X := X) o) (Coset P) := redLabelAction o e P
  let _ : MulAction (Based (X := X) o) (sites X o) := developedDeckAction o
  obtain ⟨x,black,y,read,start,finish⟩ := touch
  refine ⟨g • x,edge_carrier_moves o a sy ir g b x black,g • y,?_,
    deck_moves_peripheral_support o e P Z p loops_at g c x start,
    deck_moves_peripheral_support o e P Z p loops_at g c y finish⟩
  simp only [developed_deck_coordinate,read,mul_assoc]

include loops_at in
/-- Taking actual transverse attachments gives an invariant graph
for the developed deck action. -/
theorem transverse_graph_moves (g : Based (X := X) o)
    {u v : EdgeCarrierLabel (D := D) (t := t) o a ⊕ Coset P}
    (adj : (transverseGraph (D := D) (t := t) o a e P Z p).Adj u v) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := redLabelAction o e P
    (transverseGraph (D := D) (t := t) o a e P Z p).Adj (g • u) (g • v) := by
  rcases u with b | c <;> rcases v with b' | c'
  · exact adj
  · exact transverse_contact_moves o e P Z p loops_at a sy ir g b c' adj
  · exact transverse_contact_moves o e P Z p loops_at a sy ir g b' c adj
  · exact adj

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.transverse_graph_moves
