import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFullTransverse

/-! Peripheral fullness for every transverse component, including
a component consisting of a single red elevation. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction

open SimpleGraph
noncomputable section

variable {G A B : Type} [Group G] [MulAction G A] [MulAction G B]
variable (X : SimpleGraph (A ⊕ B)) (move : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v))

theorem selected_stabilizers_eq {x y : A ⊕ B} (path : X.Reachable x y) :
    selectedStabilizer X move x = selectedStabilizer X move y := by
  ext g
  let act : X →g X := ⟨(g • ·),fun h => move g h⟩
  exact ⟨fun h => (path.symm.trans h).trans (path.map act),
    fun h => (path.trans h).trans (path.symm.map act)⟩

theorem isolated_selected_stabilizer (x : A ⊕ B) (isolated : ∀ y,¬X.Adj x y) :
    selectedStabilizer X move x = MulAction.stabilizer G x := by
  ext g
  constructor
  · rintro ⟨trail⟩
    have endpoint {y : A ⊕ B} (w : X.Walk x y) : y = x := by
      cases w with
      | nil => rfl
      | cons edge rest => exact (isolated _ edge).elim
    exact endpoint trail
  · intro fix
    change g • x = x at fix
    change X.Reachable x (g • x)
    rw [fix]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction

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

theorem all_transverse_components_reach_red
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
    (root : Black (D := D) (t := t) o a ⊕ Coset P) (c : Coset P) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := redLabelAction o e P
    let H := selectedStabilizer (transverseGraph (D := D) (t := t) o a e P Z p)
      (transverse_graph_moves o e P Z p loops_at a sy ir) root
    Infinite (MulAction.stabilizer (Based (X := X) o) c ⊓ H : Subgroup (Based (X := X) o)) →
      (transverseGraph (D := D) (t := t) o a e P Z p).Reachable root (.inr c) := by
  let _ : MulAction (Based (X := X) o) (Black (D := D) (t := t) o a) := edgeLabelAction o a sy ir
  let _ : MulAction (Based (X := X) o) (Coset P) := redLabelAction o e P
  let T := transverseGraph (D := D) (t := t) o a e P Z p
  let move := transverse_graph_moves (D := D) (t := t) o e P Z p loops_at a sy ir
  let K := MulAction.stabilizer (Based (X := X) o) c
  let H (v : Black (D := D) (t := t) o a ⊕ Coset P) := selectedStabilizer T move v
  change Infinite (K ⊓ H root : Subgroup _) → T.Reachable root (.inr c)
  intro live
  by_cases black : ∃ b, T.Reachable root (.inl b)
  · obtain ⟨b,path⟩ := black
    have eq : H root = H (.inl b) := selected_stabilizers_eq T move path
    rw [eq] at live
    exact path.trans (transverse_component_reaches_red o e P Z p loops_at a sy ir C M N hyp largeM
      spread chambers overlap overlap' super_ unique_coset b c live)
  · cases root with
    | inl b => exact (black ⟨b,.refl _⟩).elim
    | inr d =>
      have isolated (y : Black (D := D) (t := t) o a ⊕ Coset P) : ¬ T.Adj (.inr d) y := by
        intro edge
        cases y with
        | inl b => exact black ⟨b,edge.reachable⟩
        | inr d' => exact edge
      have same : H (.inr d) = MulAction.stabilizer (Based (X := X) o) d :=
        (isolated_selected_stabilizer T move _ isolated).trans (by
          ext g
          change (Sum.inr (g • d) : Black (D := D) (t := t) o a ⊕ Coset P) = .inr d ↔ g • d = d
          exact ⟨Sum.inr.inj,congrArg Sum.inr⟩)
      rw [same] at live
      let phi : Based (X := X) o →* G := e.symm.toMonoidHom.comp (ambientDeckHom o)
      let lift : (K ⊓ MulAction.stabilizer (Based (X := X) o) d : Subgroup _) →
          (MulAction.stabilizer G c ⊓ MulAction.stabilizer G d : Subgroup G) :=
        fun g => ⟨phi g.val,g.property⟩
      have inject : Function.Injective phi := e.symm.injective.comp (ambient_deck_injective o sy ir)
      have eq := unique_coset c d (Infinite.of_injective lift
        (fun _ _ same => Subtype.ext (inject (congrArg Subtype.val same))))
      exact eq ▸ SimpleGraph.Reachable.refl _

theorem all_transverse_components_full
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
    (root : Black (D := D) (t := t) o a ⊕ Coset P) (c : Coset P) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := redLabelAction o e P
    let H := selectedStabilizer (transverseGraph (D := D) (t := t) o a e P Z p)
      (transverse_graph_moves o e P Z p loops_at a sy ir) root
    Infinite (MulAction.stabilizer (Based (X := X) o) c ⊓ H : Subgroup (Based (X := X) o)) →
      MulAction.stabilizer (Based (X := X) o) c ≤ H := by
  let _ : MulAction (Based (X := X) o) (Black (D := D) (t := t) o a) := edgeLabelAction o a sy ir
  let _ : MulAction (Based (X := X) o) (Coset P) := redLabelAction o e P
  dsimp only
  intro inf
  exact selected_stabilizer_contains_red _ (transverse_graph_moves o e P Z p loops_at a sy ir) c
    (all_transverse_components_reach_red o e P Z p loops_at a sy ir C M N hyp largeM spread chambers
      overlap overlap' super_ unique_coset root c inf)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.all_transverse_components_reach_red
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.all_transverse_components_full
