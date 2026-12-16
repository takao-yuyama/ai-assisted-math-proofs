import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedCocompactness

/-! Under the uniform separation and overlap bounds, the actual
transverse carrier forest has peripheral-full component stabilizers. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

private abbrev Based := End (Foot (X := X) (o,0))
private abbrev Black := EdgeCarrierLabel (D := D) (t := t) o a

variable (C M N : ℕ)
local notation "radius" => (2*allowance C 0 M+max N (3*C))

include loops_at in
theorem transverse_component_reaches_red
    (hyp : Rips.FourPoint (metric X o) C) (largeM : 8*C ≤ M)
    (spread : ArtinWall.WallOriginsSeparate X o radius)
    (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
      ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
        ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val, radius < dist E x.val y.val)
    (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)
    (overlap' : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (8*C) N)
    (super_ : ∀ i,ContainsLines (metric X o) (p.support i))
    (unique_coset : ∀ u v : Coset P,
      Infinite (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) → u = v)
    (b : Black (D := D) (t := t) o a) (c : Coset P) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := redLabelAction o e P
    let H := selectedStabilizer (transverseGraph (D := D) (t := t) o a e P Z p)
      (transverse_graph_moves o e P Z p loops_at a sy ir) (.inl b)
    Infinite (MulAction.stabilizer (Based (X := X) o) c ⊓ H : Subgroup (Based (X := X) o)) →
      (transverseGraph (D := D) (t := t) o a e P Z p).Reachable (.inl b) (.inr c) := by
  let _ : MulAction (Based (X := X) o) (Black (D := D) (t := t) o a) := edgeLabelAction o a sy ir
  let _ : MulAction (Based (X := X) o) (Coset P) := redLabelAction o e P
  let _ : MulAction (Based (X := X) o) (sites X o) := developedDeckAction o
  have small : 2*allowance C 0 M+3*C ≤ radius :=
    Nat.add_le_add_left (le_max_right _ _) _
  let F := edgeArrangement o a e P Z p C M
    (fun _ _ _ _ _ _ _ eq far => spread _ _ _ _ _ _ _ eq (far.trans small))
    (fun k j diff x hx y hy => small.trans_lt (chambers k j diff x hx y hy)) overlap
  let T := transverseGraph (D := D) (t := t) o a e P Z p
  have inside : T ≤ carrierGraph F := transverse_graph_le o a e P Z p C M _ _ overlap
  let root := orbitPoint X o e (1 : G)
  let move := transverse_graph_moves (D := D) (t := t) o e P Z p loops_at a sy ir
  let φ : Based (X := X) o →* G := e.symm.toMonoidHom.comp (ambientDeckHom o)
  have inject : Function.Injective φ := e.symm.injective.comp (ambient_deck_injective o sy ir)
  have cosets (u v : Coset P)
      (inf : Infinite (MulAction.stabilizer (Based (X := X) o) u ⊓ MulAction.stabilizer (Based (X := X) o) v :
        Subgroup (Based (X := X) o))) : u = v := by
    apply unique_coset
    let lift : (MulAction.stabilizer (Based (X := X) o) u ⊓ MulAction.stabilizer (Based (X := X) o) v :
          Subgroup (Based (X := X) o)) → (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) :=
      fun g => ⟨φ g.val,g.property⟩
    exact Infinite.of_injective lift (fun _ _ eq => Subtype.ext (inject (congrArg Subtype.val eq)))
  have equivariant : Equivariant (G := Based (X := X) o) F :=
    ⟨fun g x v h => edge_carrier_moves o a sy ir g x v h,
      fun g x v h => deck_moves_peripheral_support o e P Z p loops_at g x v h⟩
  have nonempty (x : Black (D := D) (t := t) o a) : (F.black x).Nonempty := by
    obtain ⟨_,⟨u,rfl⟩⟩ := x
    exact ⟨physicalSite o u.val,wall_carrier_contains_origin o u⟩
  have farther (x y : Black (D := D) (t := t) o a) (different : x ≠ y) :
      ∀ z ∈ F.black x, ∀ w ∈ F.black y, radius < (metric X o).d z w := by
    obtain ⟨_,⟨u,rfl⟩⟩ := x
    obtain ⟨_,⟨v,rfl⟩⟩ := y
    exact wall_carriers_apart o _ spread chambers u v (fun eq => different (Subtype.ext eq))
  have overlapF (u v : Coset P) (different : u ≠ v) :
      OverlapBound (metric X o) (F.red u) (F.red v) (0+8*C) N := by
    change OverlapBound (metric X o) (peripheralSupport X o e P Z p u)
      (peripheralSupport X o e P Z p v) (0+8*C) N
    simpa only [Nat.zero_add] using overlap' u v different
  exact selected_component_reaches_red F T move equivariant inside (geodesic X o) hyp root
    (developed_deck_isometric o) (ball_finite X o root) (developed_deck_proper o sy ir root)
    (by omega) N farther overlapF nonempty
    (fun x => CutLocal.wall_chamber_convex X o _ x.val.1.val _ x.val.2)
    (fun y => peripheral_support_superconvex X o e P Z p y super_) cosets
    (fun x => edge_carrier_near_stabilizer o a sy ir x root)
    (fun y => red_carrier_near_stabilizer o e P Z p loops_at root y)
    (fun x y h => line_supplies_contact o a e P Z p x y
      (peripheral_support_superconvex X o e P Z p y super_) h)
    b c (peripheral_support_nonempty X o e P Z p c)

include loops_at in
theorem transverse_component_full
    (hyp : Rips.FourPoint (metric X o) C) (largeM : 8*C ≤ M)
    (spread : ArtinWall.WallOriginsSeparate X o radius)
    (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
      ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
        ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val, radius < dist E x.val y.val)
    (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)
    (overlap' : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (8*C) N)
    (super_ : ∀ i,ContainsLines (metric X o) (p.support i))
    (unique_coset : ∀ u v : Coset P,
      Infinite (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) → u = v)
    (b : Black (D := D) (t := t) o a) (c : Coset P) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := redLabelAction o e P
    let H := selectedStabilizer (transverseGraph (D := D) (t := t) o a e P Z p)
      (transverse_graph_moves o e P Z p loops_at a sy ir) (.inl b)
    Infinite (MulAction.stabilizer (Based (X := X) o) c ⊓ H : Subgroup (Based (X := X) o)) →
      MulAction.stabilizer (Based (X := X) o) c ≤ H := by
  let _ : MulAction (Based (X := X) o) (Black (D := D) (t := t) o a) := edgeLabelAction o a sy ir
  let _ : MulAction (Based (X := X) o) (Coset P) := redLabelAction o e P
  dsimp only
  intro inf
  exact selected_stabilizer_contains_red _ (transverse_graph_moves o e P Z p loops_at a sy ir) c
    (transverse_component_reaches_red o e P Z p loops_at a sy ir C M N hyp largeM spread chambers
      overlap overlap' super_ unique_coset b c inf)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.transverse_component_reaches_red
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.transverse_component_full
