import WNGeometryRayTopology
import Mathlib.Topology.Clopen

/-! A preconnected set containing a visually separated pair meets the
set of rays confined to a bounded electric ball. The radius depends
only on the separation depth and the geometric constants. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open Set Filter Topology WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.SequenceBoundary

/-- A transitive relation holding in both directions near each point
of a preconnected space holds for every pair of points. -/
private theorem related_everywhere {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (R : X → X → Prop) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (near : ∀ x, ∀ᶠ y in 𝓝 x, R x y ∧ R y x) (a b : X) : R a b := by
  let S : Set X := {x | R a x}
  have opened : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx =>
    (near x).mono fun _ h => trans hx h.1
  have outside : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (near x).mono fun _ h hy => hx (trans hy h.2)
  have full : S = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp outside, opened⟩ ⟨a, (near a).self_of_nhds.1⟩
  change b ∈ S
  rw [full]
  exact mem_univ _

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev : T → G} {A : Axes G J I}

theorem electric_bounded_ray_of_separated_pair (m : Marking ev) (P : Presentation A)
    (sound : SoundReps A P) (big : Powers.BigPowers A.gen) (embedded : HyperbolicallyEmbedded m P)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (B : ℕ) (blocked : Bottleneck (graph m P).Adj (metric m P) B) (k : ℕ) :
    ∃ R : ℕ, ∀ {F : Set (Boundary (wordDistance m) (1 : G))}, IsPreconnected F →
      ∀ a ∈ F, ∀ b ∈ F, ¬Close a b k →
        ∃ x ∈ F, ∀ n, (metric m P).d 1 ((repr x).pt n) ≤ R := by
  obtain ⟨L, track⟩ := ordinary_tracks_electric m P sound big embedded C hyp
  let E := metric m P
  let X := geodesic_graph m P
  let h := k + C + L + 1 + 2 * B + 1
  let eg := electric_geodesics m P
  let contract := ElectricTracking.contracting m P
  refine ⟨h + 2 * L + 2 * C, ?_⟩
  intro F conn a ha b hb apart
  by_contra! escape
  let _ : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp conn
  let r (x : F) := repr x.val
  let R (x y : F) :=
    EventuallyBoth (SequenceBoundary.Same (graph m P).Adj E 1 h) (r x).pt (r y).pt
  have trans {x y z : F} (xy : R x y) (yz : R y z) : R x z := by
    obtain ⟨u, p⟩ := xy
    obtain ⟨v, q⟩ := yz
    let w := max u v
    exact ⟨w, fun i j wi wj =>
      (p i w ((Nat.le_max_left ..).trans wi) (Nat.le_max_left ..)).trans
        (q w j (Nat.le_max_right ..) ((Nat.le_max_right ..).trans wj))⟩
  have near (x : F) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨t, far⟩ := escape x.val x.property
    have cone : {y : F | Close x.val y.val t} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt (cone_nhds C hyp x.val t)
    apply Filter.mem_of_superset cone
    intro y same
    have sync := synchronized C hyp (r x) (r y) t same
    have deep (i j : ℕ) (hi : t ≤ i) (hj : t ≤ j) :=
      electric_depth eg L track contract (r x) (r y) t i j hi hj (2 * C) h sync far.le
    refine ⟨⟨t, fun i j hi hj => common_exterior X 1 h (deep i j hi hj)⟩,
      ⟨t, fun i j hi hj => common_exterior X 1 h ?_⟩⟩
    have d : Deep E 1 h ((r x).pt j) ((r y).pt i) := deep j i hj hi
    unfold Deep at d ⊢
    rw [E.symm ((r y).pt i) ((r x).pt j), add_comm (E.d 1 ((r y).pt i))]
    exact d
  obtain ⟨N, tails⟩ := related_everywhere R trans near ⟨a, ha⟩ ⟨b, hb⟩
  apply apart
  exact ⟨N, fun i j hi hj =>
    ordinary_depth (OrdinaryHyperbolicity.geodesic m) eg C L hyp contract track 1 _ _ k
      (product_of_exterior X blocked 1 (k + C + L + 1) (tails i j hi hj))⟩

#print axioms electric_bounded_ray_of_separated_pair
end WellNestedWordProblem.Geometry.RayBoundary
