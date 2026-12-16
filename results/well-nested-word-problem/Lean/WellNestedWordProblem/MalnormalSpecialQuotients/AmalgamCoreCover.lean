import WellNestedWordProblem.MalnormalSpecialQuotients.DeckActionsByHom
import WellNestedWordProblem.MalnormalSpecialQuotients.FixedCoverAmalgamBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.DeckAmalgamPieces
import WellNestedWordProblem.MalnormalSpecialQuotients.AmalgamAmbientEmbedding
import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedSubfamilyIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.FixedCoreCover

/-! The cover used in the core enlargement can retain the hull
of the two carriers, embed it, and give it exact based
intersections with each of the remaining carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] [Fintype L] [Finite I] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

theorem refine_cover_preserving_amalgam_core
    (injective : Function.Injective f)
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A F : Set (sites X o)) (B : I→Set (sites X o))
    (cvA : Convex (metric X o) A) (cvF : Convex (metric X o) F)
    (cvB : ∀ i, Convex (metric X o) (B i))
    (b : sites X o) (startA : b∈A) (startF : b∈F) (startB : ∀ i, b∈B i)
    (N : Subgroup G) [N.FiniteIndex] :
    letI := deckActionByHom X o f
    ConvexCarrierProductSeparable (G := G) (metric X o) →
    HasOrbitBank (MulAction.stabilizer G A) A → HasOrbitBank (MulAction.stabilizer G F) F →
    (∀ i, HasOrbitBank (MulAction.stabilizer G (B i)) (B i)) →
    EmbeddedCarrierInCover (metric X o) N A (2*paddedAmalgamEmbeddingRadius L C 1) →
    EmbeddedCarrierInCover (metric X o) N F (2*paddedAmalgamEmbeddingRadius L C 1) →
    ∃ K : Subgroup G, K.FiniteIndex ∧ K≤N ∧
      ∃ (T U V' : Set (sites X o)),
        A⊆U ∧ F⊆V' ∧ U⊆T ∧ V'⊆T ∧
        Convex (metric X o) T ∧ Convex (metric X o) U ∧ Convex (metric X o) V' ∧
        HasOrbitBank (MulAction.stabilizer G T) T ∧
        carrierJoin A F N≤MulAction.stabilizer G T⊓K ∧
        EmbeddedCarrierInCover (metric X o) K T 1 ∧
        (∀ x∈U, x∈Superconvex.neighborhood (metric X o) A (paddedAmalgamPieceRadius L C 1)) ∧
        (∀ x∈V', x∈Superconvex.neighborhood (metric X o) F (paddedAmalgamPieceRadius L C 1)) ∧
        EmbeddedCarrierInCover (metric X o) K F 1 ∧
        (∀ g∈K, ∀ x∈V', ∀ y∈V', (metric X o).d x (g • y)≤1 → g • F=F) ∧
        letI := MulAction.compHom (sites X o) K.subtype
        let z := vertex (V := sites X o) K
        z '' T=z '' U∪z '' V' ∧ z '' U∩z '' V'=z '' (U∩V') ∧
        (∀ {x y}, x∈z '' T → y∈z '' T → ((developedGraph X o).map z).Adj x y →
          (x∈z '' U ∧ y∈z '' U) ∨ (x∈z '' V' ∧ y∈z '' V')) ∧
        ∀ i, z '' T∩z '' B i=z '' (T∩B i) := by
  let _ := deckActionByHom X o f
  intro sep bankA bankF bankB safeA safeF
  let D := metric X o
  let R := paddedAmalgamPieceRadius L C 1
  let E₀ := paddedAmalgamEmbeddingRadius L C 1
  let H := carrierJoin A F N
  let _ := MulAction.compHom (sites X o) H.subtype
  let S := ⋃ t : Node (G := H) A F, carrier A F t
  let T := developedHull X o S
  let r := amalgamHullRadius L C+1
  let U := T∩convexNeighborhood X o A r
  let V' := T∩convexNeighborhood X o F r
  have CK : C≤E₀ := le_max_left ..
  have RK : 2*R+1≤E₀ := le_max_right ..
  have smallA : EmbeddedCarrierInCover (metric X o) N A (2*C) := by
    intro g hg x hx y hy close
    exact safeA g hg x hx y hy (close.trans (Nat.mul_le_mul_left _ CK))
  have smallF : EmbeddedCarrierInCover (metric X o) N F (2*C) := by
    intro g hg x hx y hy close
    exact safeF g hg x hx y hy (close.trans (Nat.mul_le_mul_left _ CK))
  obtain ⟨J,fJ,u,readA⟩ := bankA
  obtain ⟨J',fJ',v,readF⟩ := bankF
  let _ : Finite J := fJ
  let _ : Finite J' := fJ'
  obtain ⟨inA,inF,_,_,I',fI',w,bank⟩ :=
    convex_deck_hull_bank_in_fixed_cover X o f C hyp A F cvA cvF ⟨b,startA,startF⟩
      N u v smallA smallF readA readF
  change orbitBank H w=T at bank
  have known : HasOrbitBank H T := ⟨I',fI',w,bank⟩
  have convexT : Convex D T := convex_developed_hull X o S
  have stable (g : G) (hg : g∈H) (x : sites X o) (hx : x∈T) : g • x∈T := by
    rw [←bank]
    exact orbit_bank_stable H w ⟨g,hg⟩ (bank.symm ▸ hx)
  have fixes (g : G) (hg : g∈H) : g • T=T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact stable g hg x hx
    · intro x hx
      exact ⟨g⁻¹ • x,stable _ (H.inv_mem hg) x hx,smul_inv_smul _ _⟩
  have cIn : b∈T := inA startA
  let P (i : I) := MulAction.stabilizer G (B i)⊓N
  have restricted (i : I) : HasOrbitBank (P i) (B i) :=
    restrict_orbit_bank_group _ N _ (bankB i)
  have selfSep := sep T T H H ⟨b,cIn⟩ ⟨b,cIn⟩ convexT convexT known known
  have products (i : I) := sep T (B i) H (P i) ⟨b,cIn⟩ ⟨b,startB i⟩ convexT (cvB i) known (restricted i)
  obtain ⟨K,index,keep,below,short,_,exactInter⟩ := refine_cover_around_fixed_core
    (deck_action_by_hom_isometric X o f) (developed_metric_proper X o)
    (deck_action_by_hom_free X o f injective) T H B P known restricted
    (fun i => ⟨b,cIn,startB i⟩) selfSep products 1 0 N (carrier_join_le A F N)
  obtain ⟨covers,seam,cvU,cvV,_,_,_,nearU,nearV,edges⟩ :=
    deck_amalgam_pieces X o (f.comp H.subtype) C 1 hyp A F cvA cvF ⟨b,startA,startF⟩
      (carrier_join_generated A F N)
      (fun h x hx y hy close => safeA h.val (carrier_join_le A F N h.property) x hx y hy close)
      (fun h x hx y hy close => safeF h.val (carrier_join_le A F N h.property) x hx y hy close)
  have both (P : Set (sites X o)) (inside : P⊆T) :
      P⊆T∩convexNeighborhood X o P r :=
    fun x hx => ⟨inside hx,neighborhood_subset_convex_neighborhood X o P r
      ⟨x,hx,(D.refl _).le.trans (Nat.zero_le _)⟩⟩
  have keepT : H≤MulAction.stabilizer G T⊓K := le_inf fixes keep
  have finiteT : HasOrbitBank (MulAction.stabilizer G T) T :=
    enlarge_orbit_bank_group (le_trans keepT inf_le_left)
      (fun g hg x hx => (show g • T=T from hg) ▸ Set.smul_mem_smul_set hx) known
  have protectT : EmbeddedCarrierInCover (metric X o) K T 1 :=
    fun g hg x hx y hy dist => fixes g (short g hg x hx y hy dist)
  have protectF : EmbeddedCarrierInCover (metric X o) K F 1 := by
    intro g hg x hx y hy dist
    exact safeF g (below hg) x hx y hy (dist.trans (by omega))
  have protectV (g : G) (hg : g∈K) (x : sites X o) (hx : x∈V') (y : sites X o) (hy : y∈V')
      (dist : D.d x (g • y)≤1) : g • F=F := by
    have restrict (k : K) (x y : sites X o) : D.d (k • x) (k • y)=D.d x y :=
      deck_action_by_hom_isometric X o f k.val x y
    let _ := MulAction.compHom (sites X o) K.subtype
    have safe : NoShortCarrierMove D K F (2*E₀) :=
      fun k a ha b hb h => safeF k.val (below k.property) a ha b hb h
    exact CarrierAmalgam.no_short_move_in_carrier_neighborhood restrict F R 1 (2*E₀) (by omega)
      safe (g := (⟨g,hg⟩ : K)) (nearV x hx) (nearV y hy) dist
  obtain ⟨all,overlap,eachEdge⟩ := ambient_deck_quotient_keeps_pieces X o H K keep T U V'
    Set.inter_subset_left Set.inter_subset_left stable (deck_action_by_hom_isometric X o f) short
    covers seam (edges (by omega))
  exact ⟨K,index,below,T,U,V',both A inA,both F inF,Set.inter_subset_left,Set.inter_subset_left,
    convexT,cvU,cvV,finiteT,keepT,protectT,nearU,nearV,protectF,protectV,all,overlap,eachEdge,exactInter⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.refine_cover_preserving_amalgam_core
