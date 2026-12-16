import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedCarrierAmalgam
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexNeighborhood
import WellNestedWordProblem.MalnormalSpecialQuotients.ThickAmalgamQuotient
import WellNestedWordProblem.MalnormalSpecialQuotients.GateNearIntersection
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitEdgesInCarriers

/-! The convex hull of a carrier join decomposes in its deck
quotient. An extra unit of thickness ensures that each edge
also lies within one of the two pieces. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {L V G : Type} [Fintype L] [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

def amalgamHullRadius (L : Type) [Fintype L] (C : ℕ) : ℕ := Fintype.card L*(11*C)

def amalgamPieceRadius (L : Type) [Fintype L] (C : ℕ) : ℕ :=
  Fintype.card L*(2*C+4*amalgamHullRadius L C)+amalgamHullRadius L C

def amalgamEmbeddingRadius (L : Type) [Fintype L] (C : ℕ) : ℕ :=
  max C (2*amalgamPieceRadius L C+1)

def paddedAmalgamPieceRadius (L : Type) [Fintype L] (C padding : ℕ) : ℕ :=
  let r := amalgamHullRadius L C+padding
  Fintype.card L*(2*C+4*r)+r

def paddedAmalgamEmbeddingRadius (L : Type) [Fintype L] (C padding : ℕ) : ℕ :=
  max C (2*paddedAmalgamPieceRadius L C padding+1)

theorem deck_amalgam_pieces
    (C padding : ℕ) (hyp : Rips.FourPoint (metric X o) C) (A B : Set (sites X o))
    (cvA : Convex (metric X o) A) (cvB : Convex (metric X o) B) (contact : (A∩B).Nonempty) :
    letI := Development.deck X o
    letI := MulAction.compHom (sites X o) f
    let K := paddedAmalgamEmbeddingRadius L C padding
    let R := paddedAmalgamPieceRadius L C padding
    MulAction.stabilizer G A ⊔ MulAction.stabilizer G B=⊤ →
    NoShortCarrierMove (metric X o) G A (2*K) →
    NoShortCarrierMove (metric X o) G B (2*K) →
    let T := developedHull X o (⋃ t : Node (G := G) A B, carrier A B t)
    let U := T∩convexNeighborhood X o A (amalgamHullRadius L C+padding)
    let V' := T∩convexNeighborhood X o B (amalgamHullRadius L C+padding)
    let z := vertex (V := sites X o) G
    z '' T = z '' U ∪ z '' V' ∧ z '' U ∩ z '' V' = z '' (U∩V') ∧
      Convex (metric X o) U ∧ Convex (metric X o) V' ∧
      (∀ x∈U∩V', ∃ y∈A∩B, (metric X o).d x y≤2*R) ∧
      (∀ g : G, ∀ x∈U, ∀ y∈U, (metric X o).d x (g • y)≤1 → g∈MulAction.stabilizer G A) ∧
      (∀ g : G, ∀ x∈V', ∀ y∈V', (metric X o).d x (g • y)≤1 → g∈MulAction.stabilizer G B) ∧
      (∀ x∈U, ∃ a∈A, (metric X o).d x a≤R) ∧ (∀ x∈V', ∃ b∈B, (metric X o).d x b≤R) ∧
      (1≤padding → ∀ x∈T, ∀ y∈T, (developedGraph X o).Adj x y →
        (z x∈z '' U ∧ z y∈z '' U) ∨ (z x∈z '' V' ∧ z y∈z '' V')) := by
  let _ := Development.deck X o
  let _ := MulAction.compHom (sites X o) f
  dsimp only
  intro generated safeA safeB
  let D := metric X o
  let S := ⋃ t : Node (G := G) A B, carrier A B t
  let T := developedHull X o S
  let r := amalgamHullRadius L C+padding
  let R := paddedAmalgamPieceRadius L C padding
  let K := paddedAmalgamEmbeddingRadius L C padding
  let U := T∩convexNeighborhood X o A r
  let V' := T∩convexNeighborhood X o B r
  let z := vertex (V := sites X o) G
  have iso (g : G) (x y : sites X o) : D.d (g • x) (g • y)=D.d x y := by
    change size E (((f g).val*x.val)⁻¹*((f g).val*y.val))=size E (x.val⁻¹*y.val)
    simp [mul_assoc]
  have CK : C≤K := le_max_left ..
  have RK : 2*R+1≤K := le_max_right ..
  have cT : Convex D T := convex_developed_hull X o S
  have stabilize (g : G) (x : sites X o) (hx : x∈S) : g • x∈S := by
    obtain ⟨t,there⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨move A B g t,Set.smul_mem_smul_set there⟩
  have stable (g : G) (x : sites X o) (hx : x∈T) : g • x∈T :=
    deck_preserves_developed_hull X o S (f g) (stabilize g) x hx
  have nearU (x : sites X o) (hx : x∈U) : ∃ a∈A, D.d x a≤R :=
    convex_neighborhood_in_bounded_neighborhood X o A r C hyp
      (contact.mono Set.inter_subset_left) cvA hx.2
  have nearV (x : sites X o) (hx : x∈V') : ∃ b∈B, D.d x b≤R :=
    convex_neighborhood_in_bounded_neighborhood X o B r C hyp
      (contact.mono Set.inter_subset_right) cvB hx.2
  have smaller (P : Set (sites X o)) (h : NoShortCarrierMove D G P (2*K)) :
      NoShortCarrierMove D G P (2*C) := by
    intro g x hx y hy close
    exact h g x hx y hy (close.trans (Nat.mul_le_mul_left _ CK))
  have qc : SetConvex D S (10*C) := (carrier_amalgam_is_tree_and_quasiconvex (geodesic X o)
    (developed_has_medians X o) C hyp iso A B cvA cvB contact generated
    (smaller A safeA) (smaller B safeB)).2
  have nonempty : S.Nonempty := by
    obtain ⟨x,hx,_⟩ := contact
    refine ⟨x,Set.mem_iUnion.mpr ⟨left A B (1:G),?_⟩⟩
    exact ⟨x,hx,one_smul G _⟩
  have closer (x : sites X o) (hx : x∈T) : ∃ y∈S, D.d x y≤amalgamHullRadius L C := by
    have near := developed_hull_in_bounded_neighborhood X o C (10*C) hyp S nonempty qc x hx
    simpa only [amalgamHullRadius,show C+10*C=11*C by omega] using near
  have allClose (x : sites X o) (hx : x∈T) : ∃ y∈S, D.d x y≤r := by
    obtain ⟨y,hy,dist⟩ := closer x hx
    exact ⟨y,hy,dist.trans (Nat.le_add_right ..)⟩
  have stablePiece (P : Set (sites X o)) (g : G) (hg : g∈MulAction.stabilizer G P)
      (x : sites X o) (hx : x∈T∩convexNeighborhood X o P r) :
      g • x∈T∩convexNeighborhood X o P r := by
    refine ⟨stable g x hx.1,deck_preserves_convex_neighborhood X o P r (f g) ?_ x hx.2⟩
    intro y hy
    change g • y∈P
    have member : g • y∈g • P := Set.smul_mem_smul_set hy
    exact (congrArg (fun U : Set (sites X o) => g • y∈U) (show g • P=P from hg)).mp member
  have convexPiece (P : Set (sites X o)) : Convex D (T∩convexNeighborhood X o P r) := by
    intro x hx y hy w between
    exact ⟨cT x hx.1 y hy.1 w between,
      convex_neighborhood_convex X o P r x hx.2 y hy.2 w between⟩
  change z '' T = z '' U ∪ z '' V' ∧ z '' U ∩ z '' V' = z '' (U∩V') ∧
    Convex D U ∧ Convex D V' ∧ (∀ x∈U∩V', ∃ y∈A∩B, D.d x y≤2*R) ∧
    (∀ g : G, ∀ x∈U, ∀ y∈U, D.d x (g • y)≤1 → g∈MulAction.stabilizer G A) ∧
    (∀ g : G, ∀ x∈V', ∀ y∈V', D.d x (g • y)≤1 → g∈MulAction.stabilizer G B) ∧
      (∀ x∈U, ∃ a∈A, D.d x a≤R) ∧ (∀ x∈V', ∃ b∈B, D.d x b≤R) ∧
      (1≤padding → ∀ x∈T, ∀ y∈T, (developedGraph X o).Adj x y →
        (z x∈z '' U ∧ z y∈z '' U) ∨ (z x∈z '' V' ∧ z y∈z '' V'))
  refine ⟨quotient_covered_by_near_pieces iso A B T U V' r allClose stable
    (fun _ hx close => ⟨hx,neighborhood_subset_convex_neighborhood X o A r close⟩) Set.inter_subset_left
    (fun _ hx close => ⟨hx,neighborhood_subset_convex_neighborhood X o B r close⟩) Set.inter_subset_left,
    exact_intersection_of_thickened_amalgam_pieces (geodesic X o) (developed_has_medians X o)
      C K R R hyp CK (by omega) iso A B U V' cvA cvB contact generated safeA safeB
      nearU nearV (stablePiece A) (stablePiece B),convexPiece A,convexPiece B,?_,?_,?_,nearU,nearV,?_⟩
  · intro x hx
    have gateA := gated_of_medians (developed_has_medians X o) (contact.mono Set.inter_subset_left) cvA
    simpa only [Nat.two_mul] using near_intersection_of_meeting_carriers cvB gateA contact
      (nearU x hx.1) (nearV x hx.2)
  · intro g x hx y hy short
    exact CarrierAmalgam.no_short_move_in_carrier_neighborhood iso A R 1 (2*K) (by omega)
      safeA (nearU x hx) (nearU y hy) short
  · intro g x hx y hy short
    exact CarrierAmalgam.no_short_move_in_carrier_neighborhood iso B R 1 (2*K) (by omega)
      safeB (nearV x hx) (nearV y hy) short
  · intro padded x hx y hy edge
    have bank (v : sites X o) (hv : v∈T) :
        ∃ (g : G) (a : sites X o), (a∈A ∨ a∈B) ∧ D.d v (g • a)≤amalgamHullRadius L C := by
      obtain ⟨u,hu,dist⟩ := closer v hv
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
      rcases every_node A B i with ⟨g,rfl⟩|⟨g,rfl⟩
      · obtain ⟨a,ha,rfl⟩ := (show u∈g • A from hi)
        exact ⟨g,a,Or.inl ha,dist⟩
      · obtain ⟨b,hb,rfl⟩ := (show u∈g • B from hi)
        exact ⟨g,b,Or.inr hb,dist⟩
    have pad : amalgamHullRadius L C+1≤r := Nat.add_le_add_left padded _
    exact adj_of_quotient_near_carriers X o iso A B T U V' (amalgamHullRadius L C) stable bank
      (fun v hv ⟨a,ha,closeToA⟩ => ⟨hv,neighborhood_subset_convex_neighborhood X o A r ⟨a,ha,closeToA.trans pad⟩⟩)
      (fun v hv ⟨b,hb,closeToB⟩ => ⟨hv,neighborhood_subset_convex_neighborhood X o B r ⟨b,hb,closeToB.trans pad⟩⟩)
      hx hy edge

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.deck_amalgam_pieces
